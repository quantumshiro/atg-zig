//! Bounded tasks in §10. Issue all connections, port counts, input
//! addresses and work caps before seeing any input assignment.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const net = @import("network.zig");
const wide = @import("wide.zig");
pub const grouped = @import("task_grouped.zig");
pub const replicas = @import("task_replicas.zig");
pub const tree = @import("task_tree.zig");
fn plus(x: usize, y: usize) !usize {
    return math.add(usize, x, y);
}
fn mul(x: usize, y: usize) !usize {
    return math.mul(usize, x, y);
}

/// The lanes are in source order. On the receiving port a lookup at
/// lane j reads source lane j XOR shift, including its true width.
pub const Message = struct {
    from: usize,
    to: usize,
    shift: usize = 0,
    widths: []const usize,
    /// If present, append forced zeros to each field up to this size.
    padding: ?usize = null,
};

/// An entry in owners transfers one complete interval on *every* leg
/// of this base to the named task. Bits use base, leg, interval order.
pub const Open = struct { legs: usize, owners: []const usize };

pub const Endpoint = struct { message: usize, lane: usize = 0 };
pub const Interval = struct { base: usize, leg: usize, group: usize };
pub const Binding = struct {
    port: union(enum) { send: Endpoint, receive: Endpoint, open: Interval },
    first: usize = 0,
    count: ?usize = null,
};
pub const Position = struct { task: usize, recipe: usize, fields: []const Binding };

pub const Layout = struct {
    tasks: usize,
    /// Common interval length Q.
    q: usize,
    bases: []const Open,
    messages: []const Message,
    positions: []const Position,
};

pub const Limits = struct {
    /// Total explicit records including bases, groups, lanes and bindings.
    records: usize,
    open_bits: usize,
    message_bits: usize,
    task_ports: usize,
    task_work: usize,
    block_work: usize,
    key_bits: usize,
};

pub const Cost = struct {
    ports: usize = 0,
    intervals: usize = 0,
    positions: usize = 0,
    reads: usize = 0,
    keys: usize = 0,
    work: usize = 0,

    fn port(c: *Cost, n: usize) !void {
        c.ports = try plus(c.ports, 1);
        c.reads = try plus(c.reads, n);
    }
};

pub const Report = struct {
    open: usize = 0,
    /// Includes all padding and counts each shared bit once.
    traffic: usize = 0,
    padding: usize = 0,
    records: usize = 0,
    reads: usize = 0,
    work: usize = 0,
    max_work: usize = 0,
    max_ports: usize = 0,
    max_inputs: usize = 0,

    fn charge(r: *Report, count: usize, l: Limits) !void {
        if (count > l.records - r.records) return error.RecordLimit;
        r.records += count;
    }
};

/// Count every list before allocating the plan. All remaining loops
/// are bounded by these totals and the task input lengths.
fn inspect(g: Layout, recipes: []const tree.Prepared, l: Limits) !Report {
    if (g.tasks == 0 or g.q == 0 or !math.isPowerOfTwo(g.q)) return error.InvalidLayout;
    var r = Report{};
    try r.charge(g.tasks, l);
    try r.charge(g.bases.len, l);
    try r.charge(g.messages.len, l);
    try r.charge(g.positions.len, l);
    for (g.bases) |b| {
        if (b.legs == 0 or b.owners.len == 0) return error.InvalidBase;
        try r.charge(b.owners.len, l);
        for (b.owners) |id| if (id >= g.tasks) return error.InvalidTask;
        const n = try mul(try mul(b.legs, b.owners.len), g.q);
        if (n > l.open_bits - r.open) return error.OpenLimit;
        r.open += n;
    }
    for (g.messages) |m| {
        if (m.from >= g.tasks or m.to >= g.tasks) return error.InvalidTask;
        if (m.widths.len == 0 or !math.isPowerOfTwo(m.widths.len) or m.shift >= m.widths.len) return error.InvalidShift;
        try r.charge(m.widths.len, l);
        for (m.widths) |n| {
            const size = m.padding orelse n;
            if (size < n) return error.PaddingTooShort;
            if (size > l.message_bits - r.traffic) return error.TrafficLimit;
            r.traffic += size;
            r.padding += size - n;
        }
    }
    for (g.positions) |p| {
        if (p.task >= g.tasks) return error.InvalidTask;
        if (p.recipe >= recipes.len) return error.InvalidRecipe;
        try r.charge(p.fields.len, l);
        if (recipes[p.recipe].keyBits() > l.key_bits) return error.KeyTooLong;
        r.max_inputs = @max(r.max_inputs, recipes[p.recipe].inputs);
    }
    r.reads = try plus(r.open, try mul(2, r.traffic));
    if (r.reads > l.block_work) return error.WorkLimit;
    return r;
}

const Range = struct {
    offset: usize,
    size: usize,
    side: enum { open, send, receive },
    fn trim(r: Range, b: Binding) !Range {
        if (b.first > r.size) return error.OutOfRange;
        const left = r.size - b.first;
        const n = b.count orelse left;
        if (n > left) return error.OutOfRange;
        return .{ .offset = r.offset + b.first, .size = n, .side = r.side };
    }
    fn origin(r: Range, report: Report) usize {
        return r.offset + switch (r.side) {
            .open => @as(usize, 0),
            .send => report.open,
            .receive => report.open + report.traffic,
        };
    }
};
/// Each input bit arrives once at an open port and once at each
/// end of a message. The local address keeps self-loop ends distinct.
pub const Address = struct { open: bool, index: usize, local: usize };
pub const Delivery = struct { task: usize, source: Address, padding: bool };
pub const Query = struct { task: usize, recipe: usize, locations: []const Address };

const Map = struct {
    g: Layout,
    first: []usize,
    offsets: [][]usize,

    fn range(m: Map, task: usize, b: Binding) !Range {
        const g = m.g;
        switch (b.port) {
            .open => |i| {
                if (i.base >= g.bases.len) return error.InvalidInterval;
                const base = g.bases[i.base];
                if (i.leg >= base.legs or i.group >= base.owners.len) return error.InvalidInterval;
                if (base.owners[i.group] != task) return error.WrongOwner;
                return (Range{ .offset = m.first[i.base] + (i.leg * base.owners.len + i.group) * g.q, .size = g.q, .side = .open }).trim(b);
            },
            .send, .receive => |p| {
                if (p.message >= g.messages.len) return error.InvalidMessage;
                const msg = g.messages[p.message];
                if (p.lane >= msg.widths.len) return error.InvalidLane;
                const send = b.port == .send;
                if ((if (send) msg.from else msg.to) != task) return error.WrongOwner;
                const i = p.lane ^ if (send) @as(usize, 0) else msg.shift;
                return (Range{ .offset = m.offsets[p.message][i], .size = msg.widths[i], .side = if (send) .send else .receive }).trim(b);
            },
        }
    }
};

pub const Plan = struct {
    arena: std.heap.ArenaAllocator,
    report: Report,
    tasks: []const Cost,
    recipes: []const tree.Prepared,
    queries: []const Query,
    /// Ordered by physical port (open, send, receive), independent of
    /// the order in which the local tables read their input bits.
    deliveries: []const Delivery,
    padding: []const usize,
    active: []const usize,

    pub fn deinit(p: *Plan) void {
        p.arena.deinit();
        p.* = undefined;
    }

    /// Only the prepared recipes are borrowed. The layout and all
    /// nested arrays describing its connections may be freed on return.
    pub fn issue(a: A, g: Layout, recipes: []const tree.Prepared, l: Limits) !Plan {
        var r = try inspect(g, recipes, l);
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        const temp = arena.allocator();
        const tasks = try temp.alloc(Cost, g.tasks);
        @memset(tasks, .{});
        const map = Map{
            .g = g,
            .first = try temp.alloc(usize, g.bases.len),
            .offsets = try temp.alloc([]usize, g.messages.len),
        };
        var open: usize = 0;
        for (g.bases, map.first) |base, *start| {
            start.* = open;
            for (base.owners) |task| {
                tasks[task].intervals += base.legs;
                tasks[task].reads += base.legs * g.q;
            }
            open += base.legs * g.q * base.owners.len;
        }
        const filled = try temp.alloc(bool, r.reads);
        @memset(filled, false);
        const padding = try temp.alloc(usize, r.padding);
        const active = try temp.alloc(usize, r.traffic - r.padding);
        var n: usize = 0;
        var np: usize = 0;
        var na: usize = 0;
        for (g.messages, map.offsets) |m, *offset| {
            offset.* = try temp.alloc(usize, m.widths.len);
            const start = n;
            for (m.widths, offset.*) |w, *o| {
                o.* = n;
                for (0..w) |i| {
                    active[na] = n + i;
                    na += 1;
                }
                const size = m.padding orelse w;
                for (w..size) |i| {
                    padding[np] = n + i;
                    filled[r.open + n + i] = true;
                    filled[r.open + r.traffic + n + i] = true;
                    np += 1;
                }
                n += size;
            }
            try tasks[m.from].port(n - start);
            try tasks[m.to].port(n - start);
        }
        // Include a halt step even for a task with an empty product.
        for (tasks) |*c| {
            if (c.ports > l.task_ports) return error.PortLimit;
            c.work = try plus(try plus(c.reads, c.intervals), try plus(c.ports, 1));
        }
        const deliveries = try temp.alloc(Delivery, r.reads);
        const next = try temp.alloc(usize, g.tasks);
        @memset(next, 0);
        for (g.bases, map.first) |base, start| for (0..base.legs) |j| for (base.owners, 0..) |owner, i| {
            const k = start + (j * base.owners.len + i) * g.q;
            for (k..k + g.q) |pos| {
                deliveries[pos] = .{ .task = owner, .source = .{ .open = true, .index = pos, .local = next[owner] }, .padding = false };
                next[owner] += 1;
            }
        };
        for ([_]bool{ false, true }) |receive| {
            for (g.messages, map.offsets) |msg, offset| {
                const owner = if (receive) msg.to else msg.from;
                for (msg.widths, offset) |width, k| {
                    for (k..k + (msg.padding orelse width)) |pos| {
                        const id = r.open + pos + (if (receive) r.traffic else 0);
                        deliveries[id] = .{ .task = owner, .source = .{ .open = false, .index = pos, .local = next[owner] }, .padding = filled[id] };
                        next[owner] += 1;
                    }
                }
            }
        }
        for (next, tasks) |actual, allowed| if (actual != allowed.reads) return error.InconsistentPlan;
        const queries = try temp.alloc(Query, g.positions.len);
        var remaining = r.reads - 2 * r.padding;
        for (g.positions, queries) |p, *out| {
            const recipe = recipes[p.recipe];
            if (recipe.inputs > remaining) return error.ExcessInputs;
            remaining -= recipe.inputs;
            const where = try temp.alloc(Address, recipe.inputs);
            var cursor: usize = 0;
            for (p.fields) |field| {
                const span = try map.range(p.task, field);
                if (span.size > where.len - cursor) return error.InvalidShape;
                const side = span.origin(r);
                for (0..span.size) |i| {
                    if (filled[side + i]) return error.RepeatedInput;
                    filled[side + i] = true;
                    const slot = deliveries[side + i];
                    if (slot.task != p.task or slot.padding) return error.InconsistentPlan;
                    where[cursor + i] = slot.source;
                }
                cursor += span.size;
            }
            if (cursor != where.len) return error.InvalidShape;
            const c = &tasks[p.task];
            c.positions += 1;
            c.keys = try plus(c.keys, recipe.keyBits());
            // Query marker and answer, one step per key bit, and
            // one span setup for every ordered input field.
            const extra = try plus(2, try plus(recipe.keyBits(), p.fields.len));
            c.work = try plus(c.work, extra);
            out.* = .{ .task = p.task, .recipe = p.recipe, .locations = where };
        }
        if (remaining != 0 or std.mem.indexOfScalar(bool, filled, false) != null) return error.MissingInput;
        var reads: usize = 0;
        for (tasks) |c| {
            if (c.work > l.task_work or c.work > l.block_work - r.work) return error.WorkLimit;
            r.work += c.work;
            r.max_work = @max(r.max_work, c.work);
            r.max_ports = @max(r.max_ports, c.ports);
            reads = try plus(reads, c.reads);
        }
        if (reads != r.reads) return error.InconsistentPlan;
        return .{ .arena = arena, .report = r, .tasks = tasks, .recipes = recipes, .queries = queries, .deliveries = deliveries, .padding = padding, .active = active };
    }

    /// Verify public claims separately from the subsequent input checks.
    pub fn check(p: Plan, report: Report, caps: []const Cost) !void {
        if (!std.meta.eql(p.report, report) or caps.len != p.tasks.len) return error.InconsistentPlan;
        for (p.tasks, caps) |x, y| if (!std.meta.eql(x, y)) return error.InconsistentPlan;
    }

    fn answer(p: Plan, d: tree.Dictionary, open: []const u1, shared: []const u1, scratch: []u1, trace: ?[]i8) !i8 {
        if (open.len != p.report.open or shared.len != p.report.traffic or scratch.len < p.report.max_inputs) return error.InvalidShape;
        if (trace) |rows| if (rows.len != p.queries.len) return error.InvalidShape;
        var sign: i8 = 1;
        for (p.padding) |i| if (shared[i] != 0) {
            sign = 0;
        };
        for (p.queries, 0..) |q, i| {
            const input = scratch[0..q.locations.len];
            for (q.locations, input) |loc, *x| x.* = if (loc.open) open[loc.index] else shared[loc.index];
            const value = try d.query(p.recipes[q.recipe], input);
            if (trace) |rows| rows[i] = value;
            sign *= value;
        }
        return sign;
    }

    /// A noncanonical pad bit contributes zero. Absent advice is an
    /// error, so forgetting a recipe cannot silently remove its paths.
    pub fn evaluate(p: Plan, a: A, d: tree.Dictionary, open: []const u1, shared: []const u1, trace: ?[]i8) !i8 {
        const scratch = try a.alloc(u1, p.report.max_inputs);
        defer a.free(scratch);
        return p.answer(d, open, shared, scratch, trace);
    }

    pub fn verify(p: Plan, a: A, d: tree.Dictionary, open: []const u1, shared: []const u1, trace: []const i8, sign: i8) !bool {
        if (trace.len != p.queries.len) return false;
        const expected = try a.alloc(i8, p.queries.len);
        defer a.free(expected);
        const value = try p.evaluate(a, d, open, shared, expected);
        return value == sign and std.mem.eql(i8, trace, expected);
    }

    /// Lift each dictionary query to a ternary tensor and eliminate
    /// the active shared bits. Padding contributes one possible value.
    /// Outputs follow the base, leg, group and low-bit order.
    pub fn contractWide(p: Plan, a: A, d: tree.Dictionary, unsigned: bool, max_work: u128) !wide.Tensor {
        var remaining = max_work;
        return p.contractWideBudget(a, d, unsigned, &remaining);
    }

    /// Charge dictionary reads and variable elimination to one shared
    /// budget. A failed call leaves it unchanged.
    pub fn contractWideBudget(p: Plan, a: A, d: tree.Dictionary, unsigned: bool, remaining: *u128) !wide.Tensor {
        var fuel = remaining.*;
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const mem = arena.allocator();
        const dims = try mem.alloc(usize, try plus(p.report.open, p.active.len));
        @memset(dims, 2);
        const outputs = try mem.alloc(usize, p.report.open);
        for (outputs, 0..) |*dst, i| dst.* = i;
        const indices = try mem.alloc(usize, p.report.traffic);
        for (p.active, 0..) |at, i| indices[at] = p.report.open + i;
        const bits = try mem.alloc(u1, p.report.max_inputs);
        const factors = try mem.alloc(net.Factor(i128), p.queries.len);
        for (p.queries, factors) |q, *f| {
            const t0 = p.recipes[q.recipe];
            if (q.locations.len >= @bitSizeOf(usize)) return error.OperationBudgetExceeded;
            const n = @as(usize, 1) << @intCast(q.locations.len);
            const cost = @as(u128, t0.keyBits()) + 2;
            if (cost > fuel / n) return error.OperationBudgetExceeded;
            fuel -= cost * n;
            const ids = try mem.alloc(usize, q.locations.len);
            for (q.locations, ids) |loc, *id| id.* = if (loc.open) loc.index else indices[loc.index];
            const data = try mem.alloc(i128, n);
            const key = bits[0..ids.len];
            for (data, 0..) |*v, k| {
                for (key, 0..) |*b, i| b.* = @truncate(k >> @intCast(key.len - 1 - i));
                const value = try d.query(t0, key);
                v.* = if (unsigned) @as(i128, @abs(value)) else value;
            }
            f.* = .{ .variables = ids, .data = data };
        }
        const network = net.Network(i128){ .dims = dims, .outputs = outputs, .factors = factors };
        const result = try network.contractWideBudget(a, &fuel);
        remaining.* = fuel;
        return result;
    }

    /// Reference evaluator for one external assignment. It visits
    /// only assignments with canonical padding, each exactly once.
    pub fn contract(p: Plan, a: A, d: tree.Dictionary, open: []const u1, max_work: u128) !Result {
        if (open.len != p.report.open) return error.InvalidShape;
        if (p.active.len >= 127) return error.OperationBudgetExceeded;
        const paths = @as(u128, 1) << @intCast(p.active.len);
        if (@as(u128, p.report.work) > max_work / paths) return error.OperationBudgetExceeded;
        const scratch = try a.alloc(u1, p.report.max_inputs);
        defer a.free(scratch);
        const shared = try a.alloc(u1, p.report.traffic);
        defer a.free(shared);
        @memset(shared, 0);
        var out = Result{ .assignments = paths, .work = paths * p.report.work };
        var j: u128 = 0;
        while (j < paths) : (j += 1) {
            for (p.active, 0..) |at, i| shared[at] = @truncate(j >> @intCast(i));
            const s = try p.answer(d, open, shared, scratch, null);
            out.value += s;
            out.surviving += @abs(s);
        }
        return out;
    }
};

pub const Result = struct {
    assignments: u128,
    work: u128,
    surviving: u128 = 0,
    value: i128 = 0,
};

const trial = Limits{
    .records = 256,
    .open_bits = 128,
    .message_bits = 256,
    .task_ports = 32,
    .task_work = 1024,
    .block_work = 8192,
    .key_bits = 128,
};
const keys = tree.Limits{ .key_bits = 128, .scratch_bits = 32, .operations = 32 };
const advice = tree.Advice{ .rows = 32, .vertices = 1024, .operations = 8192 };
const example_recipes = [_]tree.Node{
    .{ .inputs = 2, .body = .{ .leaf = .{ .legs = 2, .data = &.{ 1, 0, 0, 1 } } } },
    .{ .inputs = 3, .body = .{ .leaf = .{ .legs = 3, .data = &.{ 1, 0, 0, 1, 0, 1, 1, 0 } } } },
    .{ .inputs = 3, .body = .{ .leaf = .{ .legs = 3, .data = &.{ 1, -1, -1, 1, -1, 1, 1, -1 } } } },
};
const opening = [_]Open{.{ .legs = 2, .owners = &.{0} }};
const abc = [_]Message{.{ .from = 0, .to = 1, .shift = 1, .widths = &.{ 1, 2 }, .padding = 3 }};
const positions = [_]Position{
    .{ .recipe = 0, .task = 0, .fields = &.{
        .{ .port = .{ .open = .{ .base = 0, .leg = 0, .group = 0 } } },
        .{ .port = .{ .send = .{ .message = 0 } } },
    } },
    .{ .recipe = 1, .task = 0, .fields = &.{
        .{ .port = .{ .open = .{ .base = 0, .leg = 1, .group = 0 } } },
        .{ .port = .{ .send = .{ .message = 0, .lane = 1 } } },
    } },
    .{ .recipe = 2, .task = 1, .fields = &.{
        .{ .port = .{ .receive = .{ .message = 0 } } },
        .{ .port = .{ .receive = .{ .message = 0, .lane = 1 } } },
    } },
};
const example = Layout{ .tasks = 2, .q = 1, .bases = &opening, .messages = &abc, .positions = &positions };
fn prepare(a: A, n: usize) !tree.Prepared {
    return (tree.Tree{ .nodes = example_recipes[n..][0..1] }).prepare(a, keys);
}

fn checkNetwork(a: A) !void {
    var p0 = try prepare(a, 0);
    defer p0.deinit();
    var p1 = try prepare(a, 1);
    defer p1.deinit();
    var p2 = try prepare(a, 2);
    defer p2.deinit();
    const recipes = [_]tree.Prepared{ p0, p1, p2 };
    var plan = try Plan.issue(a, example, &recipes, trial);
    defer plan.deinit();
    try t.expectEqual(6, plan.report.traffic);
    try t.expectEqual(3, plan.report.padding);
    try t.expectEqual(14, plan.report.reads);
    try t.expectEqual(2, plan.tasks[0].intervals);
    var d = try tree.Dictionary.compile(a, &recipes, advice);
    defer d.deinit();
    var trace: [3]i8 = undefined;
    const word = [_]u1{ 1, 0, 0, 1, 1, 0 };
    const sign = try plan.evaluate(a, d, &.{ 1, 0 }, &word, &trace);
    try t.expectEqual(-1, sign);
    try t.expect(try plan.verify(a, d, &.{ 1, 0 }, &word, &trace, sign));
    trace[0] = -1;
    try t.expect(!try plan.verify(a, d, &.{ 1, 0 }, &word, &trace, sign));
    try t.expectEqual(0, try plan.evaluate(a, d, &.{ 1, 0 }, &.{ 1, 1, 0, 1, 1, 0 }, null));
    const result = try plan.contract(a, d, &.{ 1, 0 }, 10000);
    try t.expectEqual(-2, result.value);
    try t.expectEqual(8, result.assignments);
    try t.expectEqual(2, result.surviving);
}

test "opposite XOR ports read translated widths while padding has only one admissible assignment" {
    try t.checkAllAllocationFailures(t.allocator, checkNetwork, .{});
}

test "all public caps and interval owners are fixed before reading any input bit" {
    const a = t.allocator;
    var p0 = try prepare(a, 0);
    defer p0.deinit();
    var p1 = try prepare(a, 1);
    defer p1.deinit();
    var p2 = try prepare(a, 2);
    defer p2.deinit();
    const recipes = [_]tree.Prepared{ p0, p1, p2 };
    var plan = try Plan.issue(a, example, &recipes, trial);
    defer plan.deinit();
    try plan.check(plan.report, plan.tasks);
    var claim = plan.report;
    claim.traffic *= 2;
    try t.expectError(error.InconsistentPlan, plan.check(claim, plan.tasks));
    var cap = trial;
    cap.block_work = plan.report.work - 1;
    try t.expectError(error.WorkLimit, Plan.issue(a, example, &recipes, cap));
    cap = trial;
    cap.task_work = plan.report.max_work - 1;
    try t.expectError(error.WorkLimit, Plan.issue(a, example, &recipes, cap));
    cap = trial;
    cap.records = plan.report.records - 1;
    try t.expectError(error.RecordLimit, Plan.issue(a, example, &recipes, cap));
    var g = example;
    var items = positions;
    g.positions = &items;
    items[1].task = 1;
    try t.expectError(error.WrongOwner, Plan.issue(a, g, &recipes, trial));
    items = positions;
    items[2].fields = &.{
        .{ .port = .{ .receive = .{ .message = 0 } } },
        .{ .port = .{ .receive = .{ .message = 0 } }, .count = 1 },
    };
    try t.expectError(error.RepeatedInput, Plan.issue(a, g, &recipes, trial));
    g.positions = positions[0..2];
    try t.expectError(error.MissingInput, Plan.issue(a, g, &recipes, trial));
    var d = try tree.Dictionary.compile(a, recipes[0..2], advice);
    defer d.deinit();
    try t.expectError(error.MissingRecipe, plan.contract(a, d, &.{ 1, 0 }, 10000));
    try t.expectError(error.OperationBudgetExceeded, plan.contract(a, d, &.{ 1, 0 }, plan.report.work * 8 - 1));
}

test "self-loop is one shared string with two ports, no auxiliary path" {
    const a = t.allocator;
    var p = try prepare(a, 0);
    defer p.deinit();
    const g = Layout{ .tasks = 1, .q = 2, .bases = &.{}, .messages = &.{.{ .from = 0, .to = 0, .widths = &.{1} }}, .positions = &.{.{ .recipe = 0, .task = 0, .fields = &.{
        .{ .port = .{ .send = .{ .message = 0 } } },
        .{ .port = .{ .receive = .{ .message = 0 } } },
    } }} };
    const recipes = [_]tree.Prepared{p};
    var plan = try Plan.issue(a, g, &recipes, trial);
    defer plan.deinit();
    var d = try tree.Dictionary.compile(a, &recipes, advice);
    defer d.deinit();
    const value = try plan.contract(a, d, &.{}, 1024);
    try t.expectEqual(2, value.value);
    try t.expectEqual(1, plan.report.traffic);
    try t.expectEqual(2, plan.report.max_ports);
    try t.expectEqual(2, plan.report.reads);
}

test "wide contractions agree with all open evaluations and unsigned path counts" {
    const a = t.allocator;
    var p0 = try prepare(a, 0);
    defer p0.deinit();
    var p1 = try prepare(a, 1);
    defer p1.deinit();
    var p2 = try prepare(a, 2);
    defer p2.deinit();
    const recipes = [_]tree.Prepared{ p0, p1, p2 };
    var d = try tree.Dictionary.compile(a, &recipes, advice);
    defer d.deinit();
    var plan = try Plan.issue(a, example, &recipes, trial);
    defer plan.deinit();
    try t.expectError(error.OperationBudgetExceeded, plan.contractWide(a, d, false, 5));
    var signed = try plan.contractWide(a, d, false, 10000);
    defer signed.deinit();
    var magnitude = try plan.contractWide(a, d, true, 10000);
    defer magnitude.deinit();
    try t.expectEqualSlices(usize, &.{ 2, 2 }, signed.dims);
    for (signed.data, magnitude.data, 0..) |x, y, i| {
        const b = [_]u1{ @truncate(i >> 1), @truncate(i) };
        const v = try plan.contract(a, d, &b, 10000);
        var z = try wide.Sum.fromInt(a, v.value);
        defer z.deinit(a);
        var u = try wide.Sum.fromInt(a, v.surviving);
        defer u.deinit(a);
        try t.expect(try x.eql(a, z));
        try t.expect(try y.eql(a, u));
    }
}
