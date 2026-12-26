//! Turn a repacking from §10 into messages, local dictionary positions
//! and equality relays. Shared fields are always in source-lane order.
const std = @import("std");
const math = std.math;
const t = std.testing;
const A = std.mem.Allocator;
const tasks = @import("tasks.zig");
const tree = tasks.tree;
const lanes = @import("lanes.zig");
const repack = @import("repack.zig");
const Layout = @import("energy.zig").Layout;
const Budget = @import("task_replicas.zig").Budget;
const Fields = std.ArrayList(tasks.Binding);

pub const Input = struct {
    /// One entry per original base. Each leg supplies w bits per lane.
    legs: []const usize,
    w: usize = 1,
    /// Recipe per original position, indexed by base, then lane.
    /// Input order is open legs, then incident fields in arc order.
    sites: []const usize,
    recipes: []const tree.Prepared,
};

pub const Compiled = struct {
    arena: std.heap.ArenaAllocator,
    plan: tasks.Plan,
    dictionary: tree.Dictionary,
    layout: tasks.Layout,
    wires: repack.Wiring,
    forest: Forest,
    relay: ?tree.Prepared,
    relays: usize,
    active_messages: usize,
    cut_messages: usize,

    pub fn deinit(c: *Compiled) void {
        c.wires.deinit();
        c.plan.deinit();
        c.dictionary.deinit();
        if (c.relay) |*item| item.deinit();
        c.arena.deinit();
        c.* = undefined;
    }

    /// Evaluate one original assignment. Every intermediate copy is
    /// determined. No search over the additional relay bits is needed.
    pub fn evaluate(c: Compiled, a: A, open: []const u1, original: []const u1) !i8 {
        const shared = try a.alloc(u1, c.wires.origin.len);
        defer a.free(shared);
        try c.wires.push(original, shared);
        return c.plan.evaluate(a, c.dictionary, open, shared, null);
    }

    /// Sum with the checked inverse reindexing of repack.Wiring.
    /// The independent plan.contract method visits all relay messages.
    pub fn contract(c: Compiled, a: A, open: []const u1, max_work: u128) !tasks.Result {
        if (open.len != c.plan.report.open) return error.InvalidShape;
        const k = c.wires.first.len;
        if (k >= 127) return error.OperationBudgetExceeded;
        const paths = @as(u128, 1) << @intCast(k);
        const cost = @as(u128, c.plan.report.work) + c.wires.origin.len;
        if (cost > max_work / paths) return error.OperationBudgetExceeded;
        const shared = try a.alloc(u1, c.wires.origin.len);
        defer a.free(shared);
        const bits = try a.alloc(u1, k);
        defer a.free(bits);
        var out = tasks.Result{ .assignments = paths, .work = paths * cost };
        var i: u128 = 0;
        while (i < paths) : (i += 1) {
            for (bits, 0..) |*b, j| b.* = @truncate(i >> @intCast(j));
            try c.wires.push(bits, shared);
            const sign = try c.plan.evaluate(a, c.dictionary, open, shared, null);
            out.value += sign;
            out.surviving += @abs(sign);
        }
        return out;
    }
};

/// Orient the actual local equality tests toward the first occurrence
/// of each original bit. An edge must join occurrences of the same
/// source and the depth decreases at every non-root. Padding is isolated.
pub const Forest = struct {
    parent: []const usize,
    depth: []const usize,

    const Pair = struct {
        links: [2]?usize = .{ null, null },
        fn add(pair: *Pair, i: usize) !void {
            for (&pair.links) |*next| {
                if (next.* == i) return error.RepeatedRelay;
                if (next.* == null) {
                    next.* = i;
                    return;
                }
            }
            return error.TooManyRelays;
        }
    };

    fn read(a: A, mem: A, w: repack.Wiring, plan: tasks.Plan, offset: usize) !Forest {
        const n = w.origin.len;
        const graph = try a.alloc(Pair, n);
        defer a.free(graph);
        @memset(graph, .{});
        for (plan.queries[offset..]) |q| {
            if (q.locations.len != 2 or q.locations[0].open or q.locations[1].open) return error.InvalidRelay;
            const i = q.locations[0].index;
            const j = q.locations[1].index;
            if (i == j or w.origin[i] == null or w.origin[i] != w.origin[j]) return error.InvalidRelay;
            try graph[i].add(j);
            try graph[j].add(i);
        }
        const parent = try mem.alloc(usize, n);
        const depth = try mem.alloc(usize, n);
        @memset(parent, n);
        @memset(depth, 0);
        for (plan.padding) |i| {
            if (w.origin[i] != null) return error.InvalidPadding;
            parent[i] = i;
        }
        const queue = try a.alloc(usize, n);
        defer a.free(queue);
        for (w.first, 0..) |i, k| {
            parent[i] = i;
            queue[k] = i;
        }
        var top = w.first.len;
        var at: usize = 0;
        while (at < top) : (at += 1) {
            const v = queue[at];
            for (graph[v].links) |maybe| {
                const u = maybe orelse break;
                if (u == parent[v]) continue;
                if (parent[u] != n) return error.CyclicRelay;
                depth[u] = depth[v] + 1;
                parent[u] = v;
                queue[top] = u;
                top += 1;
            }
        }
        if (top != plan.active.len) return error.IncompleteRelay;
        const out = Forest{ .parent = parent, .depth = depth };
        try out.check(w);
        return out;
    }
    pub fn check(f: Forest, w: repack.Wiring) !void {
        try w.validate();
        if (f.parent.len != w.origin.len or f.depth.len != w.origin.len) return error.InvalidShape;
        for (w.origin, f.parent, f.depth, 0..) |origin, parent, d, j| {
            if (parent >= f.parent.len) return error.InvalidIndex;
            if (origin) |i| {
                if (j != w.first[i]) {
                    if (w.origin[parent] != i or f.depth[parent] >= d) return error.InvalidRelay;
                    continue;
                }
            }
            if (parent != j or d != 0) return error.InvalidRelay;
        }
    }
};

const relay_node = tree.Node{ .inputs = 2, .body = .{ .leaf = .{ .legs = 2, .data = &.{ 1, 0, 0, 1 } } } };
fn send(id: usize, lane: usize, first: usize, width: usize) tasks.Binding {
    return .{ .port = .{ .send = .{ .message = id, .lane = lane } }, .first = first, .count = width };
}
fn receive(id: usize, lane: usize, first: usize, width: usize) tasks.Binding {
    return .{ .port = .{ .receive = .{ .message = id, .lane = lane } }, .first = first, .count = width };
}

const Build = struct {
    mem: A,
    r: repack.Plan,
    n: usize,
    old: Layout,
    choice: lanes.Plan,
    fields: []Fields,
    eq: usize,
    cap: usize,
    messages: std.ArrayList(tasks.Message) = .empty,
    positions: std.ArrayList(tasks.Position) = .empty,
    first: []usize,
    ids: []?usize,

    fn owner(g: *const Build, v: usize, i: usize) !usize {
        const h = (try g.choice.transform.new(i)) / g.choice.transform.low;
        return g.first[v] + h % g.n / g.choice.group_sizes[v];
    }

    fn header(g: *Build, input: Input) ![]const tasks.Open {
        const lo = g.choice.transform.low;
        var bases: std.ArrayList(tasks.Open) = .empty;
        var root: usize = 0;
        for (input.legs, 0..) |legs, v| {
            g.first[v] = root;
            root += g.n / g.choice.group_sizes[v];
            const owners = try g.mem.alloc(usize, g.old.lanes / lo);
            for (owners, 0..) |*id, h| id.* = try g.owner(v, h * lo);
            for (0..g.old.lanes) |i| {
                const k = v * g.old.lanes + i;
                if (input.sites[k] >= input.recipes.len) return error.InvalidRecipe;
                for (0..legs) |j| {
                    try g.fields[k].append(g.mem, .{
                        .port = .{ .open = .{ .base = bases.items.len, .leg = j, .group = i / lo } },
                        .first = (i % lo) * input.w,
                        .count = input.w,
                    });
                }
                try g.positions.append(g.mem, .{ .recipe = input.sites[k], .task = owners[i / lo], .fields = &.{} });
            }
            if (legs != 0) try bases.append(g.mem, .{ .legs = legs, .owners = owners });
        }
        if (root != g.r.roots) return error.InvalidOwner;
        return bases.items;
    }

    fn active(g: *Build) !void {
        for (g.r.layout.arcs, g.ids) |arc, *id| {
            id.* = null;
            for (arc.widths) |w| {
                if (w != 0) break;
            } else continue;
            if (g.messages.items.len >= g.cap) return error.RecordLimit;
            id.* = g.messages.items.len;
            try g.messages.append(g.mem, .{ .from = arc.from, .to = arc.to, .shift = arc.shift, .widths = try g.mem.dupe(usize, arc.widths) });
        }
    }

    fn via(g: *Build, id: usize, src: usize, dst: usize, w: usize) !void {
        if (w == 0) return;
        const path = try g.r.path(id);
        if (path.len == 0) return error.InvalidPath;
        const first = path[0];
        try g.fields[src].append(g.mem, send(g.ids[first.arc] orelse return error.InvalidPath, first.lane, first.offset, w));
        for (path, 0..) |s, j| {
            const a = g.r.layout.arcs[s.arc];
            const m = g.ids[s.arc] orelse return error.InvalidPath;
            const lane = s.lane ^ a.shift;
            if (j + 1 == path.len) {
                try g.fields[dst].append(g.mem, receive(m, lane, s.offset, w));
                break;
            }
            const next = path[j + 1];
            const target = g.ids[next.arc] orelse return error.InvalidPath;
            if (w > g.cap - g.positions.items.len) return error.RecordLimit;
            for (0..w) |k| {
                const f = try g.mem.alloc(tasks.Binding, 2);
                f[0] = receive(m, lane, s.offset + k, 1);
                f[1] = send(target, next.lane, next.offset + k, 1);
                try g.positions.append(g.mem, .{ .task = a.to, .recipe = g.eq, .fields = f });
            }
        }
    }
};

fn transport(g: *Build, padding: ?usize) !void {
    const h = g.old.lanes;
    const low = g.choice.transform.low;
    for (g.old.arcs, 0..) |arc, id| {
        if (g.choice.exceptional[arc.from] or g.choice.exceptional[arc.to]) {
            // One two-ended message per old high coset. Transformed
            // lane order matches the checked cut order in repack.wiring.
            const shift = (try g.choice.transform.displacement(arc.shift)) % low;
            for (0..h / low) |hi| {
                const m = g.messages.items.len;
                if (m >= g.cap) return error.RecordLimit;
                const widths = try g.mem.alloc(usize, low);
                const from = (try g.r.cut(id * h + try g.choice.transform.old(hi * low))) orelse return error.InvalidCut;
                for (widths, 0..) |*w, lo| {
                    const orig = try g.choice.transform.old(hi * low + lo);
                    const c = (try g.r.cut(id * h + orig)) orelse return error.InvalidCut;
                    if (c.from.base != from.from.base or c.to.base != from.to.base or c.from.lane % low != lo or c.to.lane % low != lo ^ shift)
                        return error.SplitInterval;
                    w.* = c.width;
                    if (c.width == 0) continue;
                    try g.fields[arc.from * h + orig].append(g.mem, send(m, lo, 0, c.width));
                    try g.fields[arc.to * h + (orig ^ arc.shift)].append(g.mem, receive(m, lo ^ shift, 0, c.width));
                }
                try g.messages.append(g.mem, .{ .from = from.from.base, .to = from.to.base, .shift = shift, .widths = widths, .padding = padding });
            }
        } else {
            for (arc.widths, 0..) |w, i| try g.via(id * h + i, arc.from * h + i, arc.to * h + (i ^ arc.shift), w);
        }
    }
    for (g.positions.items[0..g.fields.len], g.fields) |*pos, f| pos.fields = f.items;
}

/// Verify the supplied route and compile it to finite tasks. The result
/// borrows the immutable input recipes and owns all address lists.
pub fn compile(a: A, old: Layout, overhead: usize, p: lanes.Parameters, choice: lanes.Plan, options: repack.Options, r: repack.Plan, input: Input, budget: Budget) !Compiled {
    const cap = budget.plan.records;
    const count = try math.mul(usize, old.bases, old.lanes);
    if (count > cap or r.layout.bases > cap or old.arcs.len > cap or r.layout.arcs.len > cap or
        input.recipes.len > cap or r.segments.len > cap or r.cuts.len > cap or
        try math.mul(usize, old.arcs.len, old.lanes) > cap or try math.mul(usize, r.layout.arcs.len, r.layout.lanes) > cap)
        return error.RecordLimit;
    if (input.legs.len != old.bases or input.sites.len != count or input.w == 0 or !math.isPowerOfTwo(input.w)) return error.InvalidShape;
    var touched: usize = 0;
    for (input.legs) |legs| {
        const n = try math.mul(usize, old.lanes, legs);
        if (n > cap - touched) return error.RecordLimit;
        touched += n;
    }
    if (try math.mul(usize, touched, input.w) > budget.plan.open_bits) return error.OpenLimit;
    var wire = try repack.wiring(a, r, old, overhead, p, choice, options, budget.plan.message_bits);
    errdefer wire.deinit();
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    const mem = arena.allocator();
    var g = Build{
        .mem = mem,
        .r = r,
        .n = p.r,
        .old = old,
        .choice = choice,
        .cap = cap,
        .eq = input.recipes.len,
        .fields = try mem.alloc(Fields, count),
        .first = try mem.alloc(usize, old.bases),
        .ids = try mem.alloc(?usize, r.layout.arcs.len),
    };
    @memset(g.fields, .empty);
    const bases = try g.header(input);
    try g.active();
    const active = g.messages.items.len;
    try transport(&g, options.cut_padding);
    const messages = g.messages.items;
    const layout = tasks.Layout{
        .tasks = r.layout.bases,
        .q = try math.mul(usize, input.w, choice.transform.low),
        .bases = bases,
        .messages = messages,
        .positions = g.positions.items,
    };
    const relays = g.positions.items.len - count;
    var relay: ?tree.Prepared = if (relays != 0) try (tree.Tree{ .nodes = &.{relay_node} }).prepare(a, budget.lookup) else null;
    errdefer if (relay) |*item| item.deinit();
    const recipes = try mem.alloc(tree.Prepared, try math.add(usize, input.recipes.len, @intFromBool(relays != 0)));
    @memcpy(recipes[0..input.recipes.len], input.recipes);
    if (relays != 0) recipes[input.recipes.len] = relay.?;
    var plan = try tasks.Plan.issue(a, layout, recipes, budget.plan);
    errdefer plan.deinit();
    if (plan.report.traffic != wire.origin.len or plan.active.len != wire.first.len + relays) return error.InconsistentPlan;
    const forest = try Forest.read(a, mem, wire, plan, count);
    const dictionary = try tree.Dictionary.compile(a, recipes, budget.advice);
    return .{ .arena = arena, .layout = layout, .plan = plan, .wires = wire, .forest = forest, .dictionary = dictionary, .relay = relay, .relays = relays, .active_messages = active, .cut_messages = messages.len - active };
}

const budget0 = Budget{
    .plan = .{ .records = 4000, .open_bits = 128, .message_bits = 512, .task_ports = 128, .task_work = 2048, .block_work = 20000, .key_bits = 256 },
    .lookup = .{ .key_bits = 256, .scratch_bits = 128, .operations = 200 },
    .advice = .{ .rows = 256, .vertices = 10000, .operations = 100000 },
};

fn signNodes(n: usize) [2]tree.Node {
    return .{
        .{ .inputs = 1, .body = .{ .leaf = .{ .legs = 1, .data = &.{ 1, -1 } } } },
        .{ .inputs = n, .body = .{ .join = .{ .children = if (n == 0)
            &.{.{ .root = 0, .fields = &.{.{ .source = .zero }} }}
        else
            &.{.{ .root = 0, .fields = &.{.{ .source = .argument }} }} } } },
    };
}

test "mixed active and padded routes sum once per original assignment" {
    const a = t.allocator;
    const heavy = [_]usize{ 6, 0, 0, 0 };
    const zero = [_]usize{0} ** 4;
    const one = [_]usize{ 0, 1, 0, 0 };
    var edges: [8]@import("energy.zig").Arc = undefined;
    for (&edges, 0..) |*edge, i| {
        const v = i % 4;
        edge.* = .{ .from = v, .to = (v + 1) % 4, .shift = i % 4, .widths = if (i == 0) &heavy else if (v == 2) &one else &zero };
    }
    const old = Layout{ .bases = 4, .lanes = 4, .arcs = &edges };
    const params = lanes.Parameters{ .reference = 32, .high = 4, .d = 2, .r = 4, .tight = true };
    var choice = try lanes.choose(a, old, 0, params);
    defer choice.deinit();
    const options = repack.Options{ .cut_padding = 6 };
    var packed_layout = try repack.compile(a, old, 0, params, choice, options);
    defer packed_layout.deinit();
    const book = [_][2]tree.Node{ signNodes(0), signNodes(2), signNodes(6) };
    var recipes: [3]tree.Prepared = undefined;
    var n: usize = 0;
    defer for (recipes[0..n]) |*p| p.deinit();
    for (&book, &recipes) |*nodes, *p| {
        p.* = try (tree.Tree{ .nodes = nodes }).prepare(a, budget0.lookup);
        n += 1;
    }
    const input = Input{ .legs = &.{ 0, 0, 0, 0 }, .sites = &.{ 2, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1 }, .recipes = &recipes };
    var c = try compile(a, old, 0, params, choice, options, packed_layout, input, budget0);
    defer c.deinit();
    try t.expectEqual(150, c.plan.report.traffic);
    try t.expectEqual(138, c.plan.report.padding);
    try t.expectEqual(300, c.plan.report.reads);
    try t.expectEqual(24, c.cut_messages);
    try t.expectEqual(4, c.relays);
    var corrupted = c.forest;
    const copy = try a.dupe(usize, c.forest.parent);
    defer a.free(copy);
    corrupted.parent = copy;
    for (c.forest.depth, 0..) |h, i| {
        if (h > 0) {
            copy[i] = i;
            break;
        }
    }
    try t.expectError(error.InvalidRelay, corrupted.check(c.wires));
    const compressed = try c.contract(a, &.{}, 1000000);
    const literal = try c.plan.contract(a, c.dictionary, &.{}, 20000000);
    try t.expectEqual(256, compressed.assignments);
    try t.expectEqual(4096, literal.assignments);
    try t.expectEqual(256, literal.surviving);
    try t.expectEqual(256, literal.value);
    try t.expectEqual(compressed.value, literal.value);
    try t.expectEqual(compressed.surviving, literal.surviving);
    var y = try c.plan.contractWide(a, c.dictionary, false, 1000000);
    defer y.deinit();
    try t.expectEqual(8, y.data[0].logFloor().?);
    var shared: [150]u1 = undefined;
    try c.wires.push(&.{ 1, 0, 1, 1, 0, 0, 0, 1 }, &shared);
    try t.expectEqual(1, try c.plan.evaluate(a, c.dictionary, &.{}, &shared, null));
    shared[0] ^= 1;
    try t.expectEqual(0, try c.plan.evaluate(a, c.dictionary, &.{}, &shared, null));
    shared[0] ^= 1;
    shared[149] = 1;
    try t.expectEqual(0, try c.plan.evaluate(a, c.dictionary, &.{}, &shared, null));
}

test "whole intervals with multiple open legs survive translated low cosets" {
    const a = t.allocator;
    const old = Layout{ .bases = 2, .lanes = 8, .arcs = &.{
        .{ .from = 0, .to = 1, .shift = 7, .widths = &.{ 1, 0, 0, 0, 0, 0, 0, 0 } },
        .{ .from = 1, .to = 0, .shift = 2, .widths = &.{ 0, 0, 0, 0, 0, 0, 0, 0 } },
    } };
    const params = lanes.Parameters{ .reference = 32, .high = 4, .d = 1, .r = 2, .tight = true };
    var choice = try lanes.choose(a, old, 0, params);
    defer choice.deinit();
    var result = try repack.compile(a, old, 0, params, choice, .{});
    defer result.deinit();
    const book = [_][2]tree.Node{ signNodes(0), signNodes(1), signNodes(2), signNodes(3) };
    var recipes: [4]tree.Prepared = undefined;
    var n: usize = 0;
    defer for (recipes[0..n]) |*p| p.deinit();
    for (&book, &recipes) |*nodes, *p| {
        p.* = try (tree.Tree{ .nodes = nodes }).prepare(a, budget0.lookup);
        n += 1;
    }
    const input = Input{ .legs = &.{ 2, 0 }, .sites = &.{ 3, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1 }, .recipes = &recipes };
    var c = try compile(a, old, 0, params, choice, .{}, result, input, budget0);
    defer c.deinit();
    try t.expectEqual(16, c.plan.report.open);
    try t.expectEqual(2, c.layout.q);
    try t.expectEqual(4, c.layout.bases[0].owners.len);
    var bits = [_]u1{0} ** 16;
    try t.expectEqual(-1, try c.evaluate(a, &bits, &.{1}));
    bits[5] = 1;
    try t.expectEqual(1, try c.evaluate(a, &bits, &.{1}));
    try t.expectEqual(0, (try c.contract(a, &bits, 10000)).value);
}
