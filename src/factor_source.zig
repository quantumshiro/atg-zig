//! Start §10 with a replicated signed graph of valence at most four.
//! Complete free ends, subdivide self-messages and bundle the low bits.
//! Public pin and message assignments remain in original variable order.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const graph = @import("factor_graph.zig");
const pad = @import("factor_pad.zig");
const energy = @import("energy.zig");
const tree = @import("task_tree.zig");
const repack = @import("repack.zig");
const tasks = @import("tasks.zig");
const program = @import("program.zig");

pub const Vertex = struct {
    ids: []const usize,
    /// One table, or one per replica, in original leg order with
    /// the first argument as the most significant bit.
    data: []const i8,
    uniform: bool = true,
};
pub const Request = struct {
    bits: usize,
    pins: []const usize,
    vertices: []const Vertex,
    /// Zero for each open variable or incompletely specified edge.
    shifts: []const usize,
    copies: usize,
    w: usize = 1,
};
pub const Options = struct {
    variables: usize = 1 << 20,
    padding: pad.Options = .{ .minimum = 4 },
};

pub const Source = struct {
    store: graph.Store,
    view: graph.View,
    layout: energy.Layout,
    wiring: repack.Wiring,
    forest: tasks.grouped.Forest,
    copies: usize,
    w: usize,
    /// Original variable indices for each successive bundle of copies.
    internal: []const usize,
    /// Number of identity vertices introduced on repeated incidences.
    loops: usize,

    pub fn deinit(s: *Source) void {
        s.store.deinit();
        s.* = undefined;
    }
    pub fn evaluate(s: Source, a: A, open: []const u1, shared: []const u1) !i8 {
        try s.forest.check(s.wiring);
        const expanded = try a.alloc(u1, s.view.shared);
        defer a.free(expanded);
        try s.wiring.push(shared, expanded);
        return s.view.evaluate(a, open, expanded);
    }
};

const End = struct { base: usize, leg: usize };
const Var = struct {
    pin: ?usize = null,
    used: usize = 0,
    ends: [2]End = undefined,

    fn add(v: *Var, e: End) !void {
        if (v.used == 2 or (v.pin != null and v.used == 1)) return error.TooManyIncidences;
        v.ends[v.used] = e;
        v.used += 1;
    }
};
const Site = struct {
    vertex: Vertex,
    /// New leg index -> original leg index.
    order: [4]usize = undefined,
    shifts: [4]usize = @splat(0),
    pins: [4]usize = undefined,
    open: usize = 0,
    used: usize = 0,

    fn next(p: *Site, leg: usize, shift: usize) !void {
        if (p.used >= p.vertex.ids.len or leg >= p.vertex.ids.len) return error.InvalidLeg;
        p.order[p.used] = leg;
        p.shifts[p.used] = shift;
        p.used += 1;
    }
    /// Attach open legs first, then nonempty fields in global arc order.
    fn attach(p: *Site, leg: usize, pin: usize) !void {
        try p.next(leg, 0);
        p.pins[p.open] = pin;
        p.open += 1;
    }

    fn prepare(p: Site, mem: A, lane: usize, w: usize, limit: tree.Limits) !tree.Prepared {
        const v = p.vertex;
        const n = v.ids.len;
        if (p.used != n) return error.MissingLeg;
        const row = @as(usize, 1) << @intCast(n);
        const count = if (v.uniform) @as(usize, 1) else w;
        const len = try math.mul(usize, row, count);
        if (len > limit.key_bits) return error.KeyTooLong;
        var index: [16]usize = undefined;
        for (0..row) |x| {
            var y: usize = 0;
            for (p.order[0..n], 0..) |old, j| {
                const bit = (x >> @intCast(n - 1 - j)) & 1;
                y |= bit << @intCast(n - 1 - old);
            }
            index[x] = y;
        }
        const data = try mem.alloc(i8, len);
        const start = if (v.uniform) 0 else lane * w;
        for (0..count) |i| for (index[0..row], 0..) |src, j| {
            data[i * row + j] = v.data[(start + i) * row + src];
        };
        const nodes = try mem.alloc(tree.Node, 1);
        nodes[0] = try tree.Tree.fromLeaf(.{ .legs = @intCast(n), .copies = w, .uniform = v.uniform, .data = data, .shifts = p.shifts });
        return (tree.Tree{ .nodes = nodes }).prepare(mem, limit);
    }
};

const Cut = struct { ends: pad.Stub, shift: usize, wire: usize, copy: bool };
const Topology = struct {
    mem: A,
    cap: usize,
    sites: std.ArrayList(Site) = .empty,
    cuts: std.ArrayList(Cut) = .empty,
    vars: []Var,
    w: usize,
    copies: usize,
    loops: usize = 0,

    fn add(topo: *Topology, v: Vertex) !usize {
        if (topo.sites.items.len >= topo.cap) return error.PositionLimit;
        if (v.ids.len > 4) return error.InvalidGate;
        const row = @as(usize, 1) << @intCast(v.ids.len);
        if (v.data.len != try math.mul(usize, row, if (v.uniform) 1 else topo.copies)) return error.InvalidTable;
        const id = topo.sites.items.len;
        try topo.sites.append(topo.mem, .{ .vertex = v });
        return id;
    }
    fn edge(topo: *Topology, src: End, dst: End, shift: usize, wire: usize, copy: bool) !void {
        try topo.cuts.append(topo.mem, .{ .ends = .{ .from = src.base, .to = dst.base }, .shift = shift / topo.w, .wire = wire, .copy = copy });
        try topo.sites.items[src.base].next(src.leg, 0);
        try topo.sites.items[dst.base].next(dst.leg, shift % topo.w);
    }

    fn build(topo: *Topology, r: Request, internal: []usize) !void {
        for (r.pins, 0..) |bit, id| {
            if (bit >= r.bits) return error.InvalidIndex;
            if (topo.vars[bit].pin != null) return error.DuplicateIndex;
            topo.vars[bit].pin = id;
        }
        for (r.vertices) |vertex| {
            const base = try topo.add(vertex);
            for (vertex.ids, 0..) |bit, j| {
                if (bit >= r.bits) return error.InvalidIndex;
                try topo.vars[bit].add(.{ .base = base, .leg = j });
            }
        }
        for (topo.vars, r.shifts) |*v, s| {
            if (s >= r.copies or (s != 0 and v.used != 2)) return error.InvalidShift;
            const need: usize = if (v.pin == null) 2 else 1;
            while (v.used < need) {
                const id = try topo.add(.{ .ids = &.{0}, .data = &.{ 1, 1 } });
                try v.add(.{ .base = id, .leg = 0 });
            }
        }
        for (topo.vars) |v| if (v.pin) |p| {
            const e = v.ends[0];
            try topo.sites.items[e.base].attach(e.leg, p);
        };
        var i: usize = 0;
        for (topo.vars, r.shifts, 0..) |v, s, bit| {
            if (v.pin != null) continue;
            internal[i] = bit;
            const x = v.ends[0];
            const y = v.ends[1];
            if (x.base == y.base) {
                const split = try topo.add(.{ .ids = &.{ 0, 0 }, .data = &.{ 1, 0, 0, 1 } });
                try topo.edge(x, .{ .base = split, .leg = 0 }, 0, i, false);
                try topo.edge(.{ .base = split, .leg = 1 }, y, s, i, true);
                topo.loops += 1;
            } else try topo.edge(x, y, s, i, false);
            i += 1;
        }
        while (topo.sites.items.len < 2) _ = try topo.add(.{ .ids = &.{}, .data = &.{1} });
    }
};

fn makeGraph(mem: A, topo: Topology, arcs: []const energy.Arc, limits: graph.Limits) !graph.View {
    const bases = topo.sites.items.len;
    const w = topo.w;
    const lanes = topo.copies / w;
    const sites = try mem.alloc(graph.Site, bases * lanes);
    var recipes: std.ArrayList(tree.Prepared) = .empty;
    for (topo.sites.items, 0..) |p, i| {
        const first = recipes.items.len;
        const needed = if (p.vertex.uniform) @as(usize, 1) else lanes;
        if (needed > limits.nodes - first) return error.NodeLimit;
        for (0..needed) |j| try recipes.append(mem, try p.prepare(mem, j, w, limits.lookup));
        const bits = try mem.alloc(usize, p.open * topo.copies);
        for (0..lanes) |j| {
            const open = bits[j * p.open * w ..][0 .. p.open * w];
            for (p.pins[0..p.open], 0..) |pin, k| for (0..w) |b| {
                open[k * w + b] = pin * topo.copies + j * w + b;
            };
            sites[i * lanes + j] = .{ .open = open, .recipe = if (p.vertex.uniform) first else first + j };
        }
    }
    const fields = try mem.alloc(graph.Field, topo.cuts.items.len * lanes);
    for (topo.cuts.items, 0..) |e, i| for (0..lanes) |j| {
        fields[i * lanes + j] = .{ .arc = i, .from = e.ends.from * lanes + j, .to = e.ends.to * lanes + (j ^ e.shift), .width = w };
    };
    return graph.assemble(mem, bases, lanes, arcs.len / bases, sites, recipes.items, fields, limits);
}

pub fn compile(a: A, r: Request, opts: Options) !Source {
    if (!math.isPowerOfTwo(r.copies) or !math.isPowerOfTwo(r.w) or r.w > r.copies or r.pins.len > r.bits or r.shifts.len != r.bits) return error.InvalidShape;
    if (r.bits > opts.variables) return error.VariableLimit;
    const l = opts.padding.graph;
    if (r.pins.len > l.open / r.copies) return error.OpenLimit;
    const count = r.bits - r.pins.len;
    if (count > l.shared / r.copies) return error.TrafficLimit;
    const lanes = r.copies / r.w;
    const max_sites = l.positions / lanes;
    if (r.vertices.len > max_sites) return error.PositionLimit;
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const temp = scratch.allocator();
    var store = try graph.Store.init(a);
    errdefer store.deinit();
    const mem = store.mem();
    const ids = try mem.alloc(usize, count);
    var topo = Topology{ .mem = temp, .vars = try temp.alloc(Var, r.bits), .w = r.w, .copies = r.copies, .cap = max_sites };
    @memset(topo.vars, .{});
    try topo.build(r, ids);
    const bases = topo.sites.items.len;
    const edges = topo.cuts.items;
    if (edges.len > l.shared / r.copies) return error.TrafficLimit;
    const pairs = try temp.alloc(pad.Stub, edges.len);
    for (edges, pairs) |e, *k| k.* = e.ends;
    var completed = try pad.complete(a, bases, pairs, opts.padding);
    defer completed.deinit();
    const size = completed.degree * bases;
    if (size > opts.padding.max_fields / lanes) return error.FieldLimit;
    const arcs = try mem.alloc(energy.Arc, size);
    const active = try mem.alloc(usize, lanes);
    const empty = try mem.alloc(usize, lanes);
    @memset(active, r.w);
    @memset(empty, 0);
    const bits = edges.len * r.copies;
    const first = try mem.alloc(usize, count * r.copies);
    const origin = try mem.alloc(?usize, bits);
    const parent = try mem.alloc(usize, bits);
    const depth = try mem.alloc(usize, bits);
    for (edges, 0..) |e, i| {
        arcs[i] = .{ .from = e.ends.from, .to = e.ends.to, .shift = e.shift, .widths = active };
        for (0..r.copies) |k| {
            const id = i * r.copies + k;
            const old = e.wire * r.copies + k;
            if (!e.copy) first[old] = id;
            origin[id] = old;
            parent[id] = first[old];
            depth[id] = @intFromBool(e.copy);
        }
    }
    for (arcs[edges.len..], completed.extra) |*dst, e| dst.* = .{ .from = e.from, .to = e.to, .shift = 0, .widths = empty };
    const view = try makeGraph(mem, topo, arcs, l);
    const layout = energy.Layout{ .bases = bases, .lanes = lanes, .arcs = arcs };
    const wiring = repack.Wiring{ .a = mem, .first = first, .origin = origin, .active = bits };
    const forest = tasks.grouped.Forest{ .parent = parent, .depth = depth };
    try forest.check(wiring);
    try view.matches(a, layout);
    return .{ .store = store, .view = view, .layout = layout, .wiring = wiring, .forest = forest, .copies = r.copies, .w = r.w, .internal = ids, .loops = topo.loops };
}

/// Accept exactly the public trivalent replica request. The interval
/// field selects the number w of copies in one local tree leaf.
pub fn fromProgram(a: A, r: tasks.replicas.Request, opts: Options) !Source {
    const p = r.program;
    if (!math.isPowerOfTwo(r.copies) or !math.isPowerOfTwo(r.interval) or r.interval > r.copies) return error.InvalidShape;
    if (p.gates.len > opts.padding.graph.positions / (r.copies / r.interval)) return error.PositionLimit;
    if (r.varying) |rows| if (rows.len != try math.mul(usize, p.gates.len, r.copies)) return error.InvalidShape;
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const temp = scratch.allocator();
    const vertices = try temp.alloc(Vertex, p.gates.len);
    for (p.gates, vertices, 0..) |*g, *v, i| {
        const k = @as(usize, 1) << g.arity;
        v.* = .{ .ids = g.ids[0..g.arity], .data = g.data[0..k] };
        if (r.varying) |rows| {
            const flat = try temp.alloc(i8, try math.mul(usize, k, r.copies));
            for (rows[i * r.copies ..][0..r.copies], 0..) |row, j| @memcpy(flat[k * j ..][0..k], row[0..k]);
            v.data = flat;
            v.uniform = false;
        }
    }
    return compile(a, .{ .bits = p.bits, .pins = p.pins, .vertices = vertices, .shifts = r.shifts, .copies = r.copies, .w = r.interval }, opts);
}

const G = program.Gate;
fn fixture(a: A) !void {
    const p = program.Program{ .bits = 3, .pins = &.{1}, .gates = &.{try G.init(&.{ 1, 0, 0 }, &.{ 1, 0, 0, 1, -1, 0, 0, -1 })} };
    var s = try fromProgram(a, .{ .program = p, .copies = 2, .interval = 1, .shifts = &.{ 1, 0, 0 } }, .{});
    defer s.deinit();
    try t.expectEqual(1, s.loops);
    try t.expectEqualSlices(usize, &.{ 0, 2 }, s.internal);
    try t.expectEqual(6, s.view.shared);
    try t.expectEqual(-1, try s.evaluate(a, &.{ 0, 1 }, &.{ 1, 1, 0, 1 }));
    const y = try s.view.contract(a, &.{ 0, 1 }, 1 << 20);
    try t.expectEqual(-8, y.value);
    try t.expectEqual(8, y.surviving);
    try t.expectEqual(0, try s.view.evaluate(a, &.{ 0, 1 }, &.{ 1, 1, 0, 1, 0, 1 }));
}

test "subdivide self-loops, complete free edges and count only consistent copies" {
    try t.checkAllAllocationFailures(t.allocator, fixture, .{});
}

test "arbitrary four-leg input with varying rows, pin permutation and two XOR components" {
    const a = t.allocator;
    var left: [4 * 16]i8 = undefined;
    var right: [4 * 4]i8 = undefined;
    for (&left, 0..) |*v, i| v.* = if ((i * 5 + i / 7) % 4 == 0) -1 else 1;
    for (&right, 0..) |*v, i| v.* = if ((i % 4 + i / 4) % 3 == 0) -1 else 1;
    const v = [_]Vertex{
        .{ .ids = &.{ 3, 0, 2, 1 }, .data = &left, .uniform = false },
        .{ .ids = &.{ 2, 3 }, .data = &right, .uniform = false },
    };
    const r = Request{ .bits = 4, .pins = &.{ 1, 0 }, .vertices = &v, .shifts = &.{ 0, 0, 2, 3 }, .copies = 4, .w = 2 };
    var src = try compile(a, r, .{});
    defer src.deinit();
    try t.expectEqual(0, src.loops);
    try t.expectEqual(4, src.view.degree);
    try t.expectEqualSlices(usize, &.{ 2, 3 }, src.internal);
    const open = [_]u1{ 1, 0, 1, 0, 1, 1, 0, 0 };
    var result: i128 = 0;
    for (0..256) |n| {
        var bits: [8]u1 = undefined;
        for (&bits, 0..) |*bit, i| bit.* = @truncate(n >> @intCast(i));
        var expected: i8 = 1;
        for (0..4) |k| {
            const l = 8 * @as(usize, bits[k + 4]) + 4 * @as(usize, open[4 + k]) + 2 * @as(usize, bits[k]) + open[k];
            const h = 2 * @as(usize, bits[k ^ 2]) + bits[4 + (k ^ 3)];
            expected *= left[16 * k + l] * right[4 * k + h];
        }
        try t.expectEqual(expected, try src.evaluate(a, &open, &bits));
        result += expected;
    }
    const y = try src.view.contract(a, &open, 1 << 25);
    try t.expectEqual(result, y.value);
    try t.expectEqual(256, y.surviving);
    left[2] = 2;
    try t.expectError(error.InvalidDigit, compile(a, r, .{}));
    try t.expectEqual(result, (try src.view.contract(a, &open, 1 << 25)).value);
}

test "replica tables agree with direct variable elimination on every pin assignment" {
    const a = t.allocator;
    const p = program.Program{ .bits = 3, .pins = &.{ 2, 0 }, .gates = &.{
        try G.init(&.{ 1, 0 }, &.{ 1, 1, 0, -1 }), try G.init(&.{ 1, 2 }, &.{ -1, 1, 0, 1 }),
    } };
    var rows: [4][8]i8 = .{ p.gates[0].data, p.gates[0].data, p.gates[1].data, p.gates[1].data };
    rows[1][0] = -1;
    for ([_]usize{ 1, 2 }) |w| {
        const r = tasks.replicas.Request{ .program = p, .copies = 2, .interval = w, .shifts = &.{ 0, 1, 0 }, .varying = &rows };
        var src = try fromProgram(a, r, .{});
        defer src.deinit();
        var replicas = try p.replicate(a, r.copies, r.shifts);
        defer replicas.deinit();
        for (@constCast(replicas.program.gates), rows) |*v, x| v.data = x;
        var signed = try replicas.program.contract(a, false);
        defer signed.deinit();
        var paths = try replicas.program.contract(a, true);
        defer paths.deinit();
        for (signed.data, paths.data, 0..) |s, n, k| {
            var pins: [4]u1 = undefined;
            for (&pins, 0..) |*b, i| b.* = @truncate(k >> @intCast(3 - i));
            const y = try src.view.contract(a, &pins, 1 << 20);
            try t.expectEqual(s, y.value);
            try t.expectEqual(n, @as(i128, @intCast(y.surviving)));
        }
    }
}

test "scalar padding, isolated pins and invalid placements" {
    const a = t.allocator;
    var one = try compile(a, .{ .bits = 0, .pins = &.{}, .vertices = &.{}, .copies = 4, .shifts = &.{} }, .{});
    defer one.deinit();
    try t.expectEqual(1, (try one.view.contract(a, &.{}, 100)).value);
    var r = Request{ .bits = 1, .pins = &.{0}, .vertices = &.{}, .copies = 2, .shifts = &.{0} };
    var pin = try compile(a, r, .{});
    defer pin.deinit();
    try t.expectEqual(1, try pin.evaluate(a, &.{ 1, 0 }, &.{}));
    r.shifts = &.{1};
    try t.expectError(error.InvalidShift, compile(a, r, .{}));
    r.shifts = &.{0};
    r.vertices = &.{.{ .ids = &.{ 0, 0 }, .data = &.{ 1, 1, 1, 1 } }};
    try t.expectError(error.TooManyIncidences, compile(a, r, .{}));
}
