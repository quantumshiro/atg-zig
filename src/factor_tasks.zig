//! Final assignment of the surviving §10 factors to bounded tasks.
//! Logical pins and the order of occupied bits stay unchanged. The
//! dictionary is shared by every alternative, including repeated levels.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const boundary = @import("factor_boundary.zig");
const graph = @import("factor_graph.zig");
const family = @import("factor_family.zig");
const tasks = @import("tasks.zig");
const tree = tasks.tree;
const ram = @import("island_ram.zig");
const sum = @import("task_sum.zig");
const Sum = @import("wide.zig").Sum;

pub const Group = sum.Group;
pub const Item = struct {
    view: graph.View,
    exponent: i256 = 0,
    /// A task number per position. By default, one task per base.
    assignment: ?[]const usize = null,
    /// Preserve the originating setting number after dropping terms.
    origin: ?usize = null,
    /// Inherited shared cut messages, including both arguments.
    cuts: ?boundary.Boundary = null,
    pub fn outside(item: Item) boundary.Boundary {
        return item.cuts orelse .{ .pins = item.view.open };
    }
};

pub const Config = struct {
    /// Original open groups in base, leg, interval, bit order. Null
    /// means one base with a single leg for each Q-bit interval.
    groups: ?[]const Group = null,
    q: usize = 1,
    /// Also specifies arity when no term survives.
    pins: ?usize = null,
    /// When null use one more than the highest assigned number.
    workers: ?usize = null,
    graph: graph.Limits = .{},
    terms: usize = 1 << 14,
    positions: usize = 1 << 22,
    /// Sum of prepared recipe header sizes, measured before sharing.
    headers: usize = 1 << 28,
    /// Charge explicit layout records across every alternative.
    records: usize = 1 << 25,
    plan: tasks.Limits = .{ .records = 1 << 22, .task_ports = 1 << 16, .open_bits = 1 << 20, .message_bits = 1 << 20, .task_work = 1 << 26, .block_work = 1 << 30, .key_bits = 1 << 20 },
    advice: tree.Advice = .{ .rows = 1 << 20, .vertices = 1 << 23, .operations = 1 << 38 },
};

pub const Alternative = struct {
    origin: usize,
    exponent: i256,
    layout: tasks.Layout,
    plan: tasks.Plan,
    roles: ?[]const sum.Role = null,

    pub fn block(x: Alternative) sum.Block {
        return .{ .layout = x.layout, .recipes = x.plan.recipes, .roles = x.roles };
    }
};

/// A program takes only settings with the same external power.
/// The indices are in their original order, including multiplicities.
pub const Slice = struct {
    allocator: A,
    pins: usize,
    exponent: i256,
    indices: []usize,
    settings: []ram.Setting,

    pub fn deinit(s: *Slice) void {
        s.allocator.free(s.indices);
        s.allocator.free(s.settings);
        s.* = undefined;
    }
    pub fn block(s: Slice) ram.Block {
        return .{ .settings = s.settings, .pins = s.pins };
    }
};

pub const Result = struct {
    allocator: A,
    value: Sum = .{},
    paths: u128 = 0,
    work: u128 = 0,
    pub fn deinit(r: *Result) void {
        r.value.deinit(r.allocator);
        r.* = undefined;
    }
};

/// Layouts and prepared metadata are owned here. The trees are
/// borrowed from the source graphs. Keep them alive during use.
pub const Terminal = struct {
    store: graph.Store,
    dictionary: tree.Dictionary,
    pins: usize,
    terms: []const Alternative,
    recipes: []const tree.Prepared,

    pub fn deinit(c: *Terminal) void {
        c.dictionary.deinit();
        c.store.deinit();
        c.* = undefined;
    }
    pub fn slice(c: Terminal, a: A, power: i256) !Slice {
        var n: usize = 0;
        for (c.terms) |x| if (x.exponent == power) {
            n += 1;
        };
        const ids = try a.alloc(usize, n);
        errdefer a.free(ids);
        const settings = try a.alloc(ram.Setting, n);
        errdefer a.free(settings);
        var k: usize = 0;
        for (c.terms, 0..) |x, i| if (x.exponent == power) {
            ids[k] = i;
            settings[k] = .{ .plan = x.plan };
            k += 1;
        };
        return .{ .allocator = a, .pins = c.pins, .exponent = power, .indices = ids, .settings = settings };
    }
    pub fn program(c: Terminal, a: A, power: i256, budget: ram.Limits) !ram.Program {
        var s = try c.slice(a, power);
        defer s.deinit();
        return ram.Program.compile(a, &.{s.block()}, c.dictionary, budget);
    }
    pub fn contract(c: Terminal, a: A, open: []const u1, max_work: u128) !Result {
        if (open.len != c.pins) return error.InvalidShape;
        var r = Result{ .allocator = a };
        errdefer r.deinit();
        for (c.terms) |z| {
            const v = try z.plan.contract(a, c.dictionary, open, max_work - r.work);
            r.work += v.work;
            r.paths = try math.add(u128, r.paths, v.surviving);
            var value = try Sum.fromInt(a, v.value);
            defer value.deinit(a);
            try r.value.appendShifted(a, value, math.cast(i128, z.exponent) orelse return error.Exponent, false);
        }
        return r;
    }
};

fn groups(mem: A, pins: usize, cfg: Config) ![]const Group {
    if (!math.isPowerOfTwo(cfg.q) or pins % cfg.q != 0) return error.PartialGroup;
    if (pins > @min(cfg.graph.open, cfg.plan.open_bits)) return error.OpenLimit;
    if (cfg.groups) |gs| {
        var n: usize = 0;
        for (gs) |g| {
            if (g.legs == 0 or g.legs > 4 or !math.isPowerOfTwo(g.intervals)) return error.InvalidBase;
            n = try math.add(usize, n, try math.mul(usize, g.legs, g.intervals));
        }
        if (n != pins / cfg.q) return error.PinMismatch;
        return gs;
    }
    const out = try mem.alloc(Group, pins / cfg.q);
    @memset(out, .{ .legs = 1, .intervals = 1 });
    return out;
}

const Assignment = struct {
    item: Item,
    count: usize,
    fn owner(j: Assignment, pos: usize) usize {
        if (j.item.assignment) |v| return v[pos];
        return pos / j.item.view.lanes;
    }
    fn init(item: Item, cfg: Config) !Assignment {
        var n = item.view.bases;
        if (item.assignment) |v| {
            if (v.len != item.view.sites.len) return error.InvalidAssignment;
            n = try math.add(usize, std.mem.max(usize, v), 1);
        }
        const workers = cfg.workers orelse n;
        if (n > workers or workers > cfg.plan.records) return error.InvalidTask;
        return .{ .item = item, .count = workers };
    }
};

const Catalog = struct {
    mem: A,
    scratch: A,
    ids: std.StringHashMapUnmanaged(usize) = .empty,
    recipes: std.ArrayList(tree.Prepared) = .empty,
    left: usize,

    /// Rebuild the key from the tree, then coalesce identical headers.
    /// Use byte values for the map so padding in u1 never matters.
    fn intern(c: *Catalog, p: tree.Prepared, limits: tree.Limits) !usize {
        var fresh = try p.tree.prepare(c.scratch, limits);
        defer fresh.deinit();
        if (fresh.inputs != p.inputs or !std.mem.eql(u1, p.header, fresh.header)) return error.InvalidRecipe;
        if (fresh.header.len > c.left) return error.HeaderLimit;
        c.left -= fresh.header.len;
        const bytes = try c.scratch.alloc(u8, fresh.header.len);
        defer c.scratch.free(bytes);
        for (fresh.header, bytes) |v, *b| b.* = v;
        if (c.ids.get(bytes)) |id| return id;
        const id = c.recipes.items.len;
        const prepared = try p.tree.prepare(c.mem, limits);
        try c.recipes.append(c.mem, prepared);
        try c.ids.put(c.mem, try c.mem.dupe(u8, bytes), id);
        return id;
    }
};

const Bindings = std.ArrayList(tasks.Binding);

fn installPins(mem: A, temp: A, j: Assignment, gs: []const Group, q: usize, rows: []Bindings, active: usize) ![]const tasks.Open {
    const g = j.item.view;
    const cuts = j.item.outside();
    const ports = try cuts.addresses(temp);
    // Recover task ownership in logical order before assembling ports.
    const owner = try temp.alloc(usize, g.open);
    for (g.sites, 0..) |s, i| for (s.open) |pin| {
        owner[pin] = j.owner(i);
    };
    const intervals = try temp.alloc(tasks.Interval, g.open / q);
    const bases = try mem.alloc(tasks.Open, gs.len);
    var base: usize = 0;
    for (gs, bases, 0..) |d, *v, i| {
        const group = try mem.alloc(usize, d.intervals);
        for (group, 0..) |*dst, k| {
            dst.* = owner[(base + k) * q];
            for (0..d.legs) |leg| {
                const id = base + leg * d.intervals + k;
                intervals[id] = .{ .base = i, .group = k, .leg = leg };
                const bits = owner[id * q ..][0..q];
                if (bits[0] != dst.*) return error.SplitBase;
                for (bits) |actual| if (actual != dst.*) return error.SplitInterval;
            }
        }
        v.* = .{ .legs = d.legs, .owners = group };
        base += d.legs * d.intervals;
    }
    var links: Bindings = .empty;
    for (g.sites, rows) |s, *r| {
        links.clearRetainingCapacity();
        var first: usize = 0;
        while (first < s.open.len) {
            const p = s.open[first];
            var count: usize = 1;
            if (p < cuts.pins) {
                while (count < q - p % q and count < s.open.len - first and s.open[first + count] == p + count) count += 1;
                try links.append(temp, .{ .port = .{ .open = intervals[p / q] }, .first = p % q, .count = count });
            } else {
                const port = ports[p - cuts.pins];
                while (count < port.width - port.offset and count < s.open.len - first and s.open[first + count] == p + count) count += 1;
                const end = tasks.Endpoint{ .message = active + port.packet, .lane = port.lane };
                try links.append(temp, .{ .port = if (port.receive) .{ .receive = end } else .{ .send = end }, .first = port.offset, .count = count });
            }
            first += count;
        }
        try r.insertSlice(mem, 0, links.items);
    }
    return bases;
}

/// Preserve source-lane order, including when an arc is split over
/// multiple workers. For each contiguous run of endpoint pairs take
/// the smallest aligned lane interval and restrict the XOR to it.
fn installWires(mem: A, j: Assignment, rows: []Bindings, bound: usize) ![]const tasks.Message {
    const g = j.item.view;
    var messages: std.ArrayList(tasks.Message) = .empty;
    var left = bound;
    var sparse_until: usize = 0;
    var i: usize = 0;
    while (i < g.wires.len) {
        const f = g.wires[i].field;
        const source = j.owner(f.from);
        const target = j.owner(f.to);
        var end = i + 1;
        while (i >= sparse_until and end < g.wires.len) : (end += 1) {
            const u = g.wires[end].field;
            if (u.arc != f.arc or j.owner(u.from) != source or j.owner(u.to) != target) break;
        }
        const diff = f.from ^ g.wires[end - 1].field.from;
        // A gap near the centre of a large arc need not allocate its
        // entire width vector. Allow at most four slots per real field.
        var size = if (diff == 0) @as(usize, 1) else @as(usize, 1) << @intCast(1 + math.log2_int(usize, diff));
        if ((size - 1) / 4 >= end - i) {
            sparse_until = end;
            size = 1;
            end = i + 1;
        }
        if (size >= left) return error.RecordLimit;
        left -= size + 1;
        const mask = size - 1;
        const widths = try mem.alloc(usize, size);
        @memset(widths, 0);
        const id = messages.items.len;
        try messages.append(mem, .{ .from = source, .to = target, .shift = (f.from ^ f.to) & mask, .widths = widths });
        for (g.wires[i..end]) |w| {
            const u = w.field;
            widths[u.from & mask] = u.width;
            try rows[u.from].append(mem, .{ .port = .{ .send = .{ .message = id, .lane = u.from & mask } } });
            try rows[u.to].append(mem, .{ .port = .{ .receive = .{ .message = id, .lane = u.to & mask } } });
        }
        i = end;
    }
    return messages.items;
}

fn installCuts(mem: A, j: Assignment, active: []const tasks.Message) ![]const tasks.Message {
    const packets = j.item.outside().packets;
    if (packets.len == 0) return active;
    const messages = try mem.alloc(tasks.Message, active.len + packets.len);
    @memcpy(messages[0..active.len], active);
    for (packets, messages[active.len..]) |q, *dst| {
        const src = j.owner(q.fields[0].from);
        const target = j.owner(q.fields[0].to);
        const widths = try mem.alloc(usize, q.fields.len);
        for (q.fields, widths) |f, *w| {
            if (j.owner(f.from) != src or j.owner(f.to) != target) return error.SplitCut;
            w.* = f.width;
        }
        dst.* = .{ .from = src, .to = target, .widths = widths, .shift = q.shift, .padding = q.padding };
    }
    return messages;
}

fn layout(c: *Catalog, j: Assignment, gs: []const Group, cfg: Config, remaining: usize) !tasks.Layout {
    const g = j.item.view;
    const mem = c.mem;
    var scratch = std.heap.ArenaAllocator.init(c.scratch);
    defer scratch.deinit();
    const temp = scratch.allocator();
    const rows = try temp.alloc(Bindings, g.sites.len);
    @memset(rows, .empty);
    const outside = j.item.outside();
    if (outside.fields > remaining or outside.packets.len > remaining - outside.fields) return error.RecordLimit;
    const active = try installWires(mem, j, rows, remaining - outside.fields - outside.packets.len);
    const bases = try installPins(mem, temp, j, gs, cfg.q, rows, active.len);
    const messages = try installCuts(mem, j, active);
    const positions = try mem.alloc(tasks.Position, g.sites.len);
    const known = try temp.alloc(?usize, g.recipes.len);
    @memset(known, null);
    for (g.sites, rows, positions, 0..) |s, row, *out, i| {
        const slot = &known[s.recipe];
        if (slot.* == null) slot.* = try c.intern(g.recipes[s.recipe], cfg.graph.lookup);
        out.* = .{ .task = j.owner(i), .recipe = slot.*.?, .fields = row.items };
    }
    return .{ .tasks = j.count, .q = cfg.q, .bases = bases, .messages = messages, .positions = positions };
}

/// Read back every query against its source site. These tests are
/// independent of the decision to coalesce or split message records.
pub fn check(a: A, g: graph.View, p: tasks.Plan) !void {
    return checkCuts(a, g, .{ .pins = g.open }, p);
}

pub fn checkCuts(a: A, g: graph.View, cuts: boundary.Boundary, p: tasks.Plan) !void {
    try cuts.validate(a, g);
    if (p.report.open != cuts.pins or p.report.traffic != try math.add(usize, g.shared, cuts.traffic) or p.report.padding != cuts.traffic - cuts.active or p.queries.len != g.sites.len) return error.InconsistentPlan;
    const ports = try cuts.addresses(a);
    defer a.free(ports);
    const cursor = try a.alloc(usize, g.sites.len);
    defer a.free(cursor);
    for (g.sites, p.queries, cursor) |s, q, *k| {
        if (s.recipe >= g.recipes.len or q.recipe >= p.recipes.len or
            !std.mem.eql(u1, p.recipes[q.recipe].header, g.recipes[s.recipe].header)) return error.InvalidRecipe;
        if (q.locations.len != g.recipes[s.recipe].inputs or q.locations.len < s.open.len) return error.InvalidArity;
        for (s.open, q.locations[0..s.open.len]) |pin, v| {
            if (pin >= g.open) return error.InvalidPin;
            if (pin < cuts.pins) {
                if (!v.open or pin != v.index) return error.InvalidPin;
            } else if (v.open or v.index != g.shared + ports[pin - cuts.pins].bit) return error.WrongBinding;
        }
        k.* = s.open.len;
    }
    var first: usize = 0;
    for (g.wires) |w| {
        if (first != w.first or w.field.width > g.shared - first) return error.InvalidOffset;
        for ([_]usize{ w.field.from, w.field.to }, [_]usize{ w.send, w.receive }) |site, start| {
            if (site >= cursor.len or cursor[site] != start) return error.InvalidOffset;
            const row = p.queries[site].locations;
            if (w.field.width > row.len - start) return error.InvalidArity;
            for (row[start..][0..w.field.width], 0..) |v, i| if (v.open or v.index != first + i) return error.WrongBinding;
            cursor[site] += w.field.width;
        }
        first += w.field.width;
    }
    if (first != g.shared) return error.InvalidOffset;
    for (cursor, p.queries) |k, q| if (k != q.locations.len) return error.InvalidArity;
}

pub fn compile(a: A, items: []const Item, cfg: Config) !Terminal {
    if (items.len > cfg.terms) return error.SettingLimit;
    const pins = cfg.pins orelse if (items.len == 0) return error.InvalidPinCount else items[0].outside().pins;
    var store = try graph.Store.init(a);
    errdefer store.deinit();
    const mem = store.mem();
    const gs = try groups(mem, pins, cfg);
    const out = try mem.alloc(Alternative, items.len);
    var catalog = Catalog{ .mem = mem, .scratch = a, .left = cfg.headers };
    var left = cfg.positions;
    var records = cfg.records;
    for (items, out, 0..) |item, *z, i| {
        const g = item.view;
        const outside = item.outside();
        if (outside.pins != pins) return error.PinMismatch;
        if (g.sites.len > left) return error.PositionLimit;
        left -= g.sites.len;
        try g.validate(a, cfg.graph);
        try outside.validate(a, g);
        const job = try Assignment.init(item, cfg);
        const bound = @min(cfg.plan.records, records);
        const l = try layout(&catalog, job, gs, cfg, bound);
        var cap = cfg.plan;
        cap.records = bound;
        // Prepared recipes may move as the catalog grows. Point every
        // plan at the final slice before publishing the result.
        const p = try tasks.Plan.issue(mem, l, catalog.recipes.items, cap);
        try checkCuts(a, g, outside, p);
        records -= p.report.records;
        z.* = .{ .origin = item.origin orelse i, .exponent = item.exponent, .layout = l, .plan = p };
        if (outside.packets.len != 0) {
            const roles = try mem.alloc(sum.Role, l.messages.len);
            const split = roles.len - outside.packets.len;
            @memset(roles[0..split], .active);
            @memset(roles[split..], .cut);
            z.roles = roles;
        }
    }
    const recipes = catalog.recipes.items;
    for (out) |*z| z.plan.recipes = recipes;
    const dictionary = try tree.Dictionary.compile(a, recipes, cfg.advice);
    return .{ .store = store, .dictionary = dictionary, .pins = pins, .terms = out, .recipes = recipes };
}

pub fn fromFamily(a: A, source: family.Family, retained_only: bool, cfg: Config) !Terminal {
    var options = cfg;
    if (options.pins == null and source.terms.len != 0) options.pins = source.terms[0].view.open;
    var list: std.ArrayList(Item) = .empty;
    defer list.deinit(a);
    for (source.terms, 0..) |term, i| {
        if (!term.keep and retained_only) continue;
        if (list.items.len >= cfg.terms) return error.SettingLimit;
        try list.append(a, .{ .view = term.view, .origin = i, .exponent = term.exponent });
    }
    return compile(a, list.items, options);
}

const truth = @import("task_truth.zig");
const spec = Config{ .q = 2, .groups = &.{.{ .legs = 2, .intervals = 1 }} };
const input = [_]u1{ 1, 0, 1, 0 };

fn example(a: A) !graph.Graph {
    var send = try truth.compile(a, 3, &.{ 1, 0, 0, 1, -1, 0, 0, -1 }, spec.graph.lookup);
    defer send.deinit();
    var receive = try truth.compile(a, 1, &.{ 1, 1 }, spec.graph.lookup);
    defer receive.deinit();
    var store = try graph.Store.init(a);
    defer store.deinit();
    const v = try graph.assemble(store.mem(), 2, 2, 1, &.{
        .{ .recipe = 0, .open = &.{ 2, 0 } }, .{ .recipe = 0, .open = &.{ 1, 3 } },
        .{ .recipe = 1, .open = &.{} },       .{ .recipe = 1, .open = &.{} },
    }, &.{ send.prepared, receive.prepared }, &.{
        .{ .arc = 0, .from = 0, .to = 3, .width = 1 }, .{ .arc = 0, .from = 1, .to = 2, .width = 1 },
    }, spec.graph);
    var grouped = try v.grouped(a, 1);
    defer grouped.deinit();
    var g = try graph.fromLayout(a, .{ .bases = 2, .lanes = 2, .arcs = &.{
        .{ .from = 0, .to = 1, .shift = 1, .widths = &.{ 1, 1 } },
        .{ .from = 1, .to = 0, .widths = &.{ 0, 0 }, .shift = 0 },
    } }, grouped.input(), spec.graph);
    errdefer g.deinit();
    const sites = try g.store.mem().dupe(graph.Site, g.view.sites);
    for (sites, v.sites) |*dst, s| dst.open = try g.store.mem().dupe(usize, s.open);
    g.view.sites = sites;
    return g;
}

fn trial(a: A, v: graph.View) !void {
    var result = try compile(a, &.{.{ .view = v }}, spec);
    defer result.deinit();
    const term = result.terms[0];
    try t.expectEqual(1, term.layout.messages.len);
    try t.expectEqual(1, term.layout.messages[0].shift);
    try t.expectEqual(2, result.recipes.len);
    try t.expectEqual(10, result.dictionary.rows);
    var sum_result = try result.contract(a, &input, 10000);
    defer sum_result.deinit();
    try t.expectEqual(1, sum_result.paths);
    try t.expectEqual(-1, sum_result.value.signum());
}

test "the terminal plan preserves both legs, nonconsecutive logical pins and an XOR shift" {
    var g = try example(t.allocator);
    defer g.deinit();
    try t.checkAllAllocationFailures(t.allocator, trial, .{g.view});
}

test "terminal settings share headers and RAM alternatives are partitioned by external power" {
    const a = t.allocator;
    var g = try example(a);
    defer g.deinit();
    const same = Item{ .view = g.view, .exponent = -2 };
    var c = try compile(a, &.{ same, .{ .view = g.view, .assignment = &.{ 0, 0, 0, 1 } }, same }, spec);
    defer c.deinit();
    try t.expectEqual(2, c.terms[1].layout.messages.len);
    try t.expectEqual(10, c.dictionary.rows);
    const block = c.terms[1].block();
    try t.expectEqual(2, block.recipes.len);
    var result = try c.contract(a, &input, 10000);
    defer result.deinit();
    try t.expectEqual(3, result.paths);
    var expected = try Sum.fromInt(a, @as(i32, -3));
    defer expected.deinit(a);
    var doubled = try result.value.shifted(a, 1, false);
    defer doubled.deinit(a);
    try t.expect(try doubled.eql(a, expected));
    var only = try c.slice(a, -2);
    defer only.deinit();
    try t.expectEqualSlices(usize, &.{ 0, 2 }, only.indices);
    var p = try c.program(a, -2, .{});
    defer p.deinit();
    try p.verify(a, &.{only.block()}, c.dictionary, .{});
    for (0..2) |k| for (0..4) |bits| {
        const message = [_]u1{ @truncate(bits), @truncate(bits >> 1) };
        var path = try p.run(a, &input, &.{.{ .setting = k, .shared = &message }});
        defer path.deinit();
        try t.expectEqual(try g.view.evaluate(a, &input, &message), path.sign());
    };
    try t.expectError(error.SplitInterval, compile(a, &.{.{ .view = g.view, .assignment = &.{ 0, 1, 0, 1 } }}, spec));
    var cfg = spec;
    cfg.q = 1;
    cfg.groups = &.{.{ .legs = 4, .intervals = 1 }};
    try t.expectError(error.SplitBase, compile(a, &.{.{ .view = g.view, .assignment = &.{ 0, 1, 0, 1 } }}, cfg));
    cfg = spec;
    cfg.headers = 1;
    try t.expectError(error.HeaderLimit, compile(a, &.{same}, cfg));
    cfg = spec;
    cfg.records = c.terms[0].plan.report.records;
    try t.expectError(error.RecordLimit, compile(a, &.{ same, same }, cfg));
}

test "a fully discarded family has zero paths and retains its logical arity" {
    const a = t.allocator;
    var c = try compile(a, &.{}, .{ .pins = 4 });
    defer c.deinit();
    var s = try c.slice(a, 5);
    defer s.deinit();
    try t.expectEqual(4, try s.block().width());
    var r = try c.contract(a, &input, 100);
    defer r.deinit();
    try t.expectEqual(0, r.paths);
    try t.expectEqual(0, r.value.signum());
}
