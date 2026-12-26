//! Degree restoration, §10. Each old field acquires a path consisting
//! of a tie, one segment in the concatenation, and a second tie. No
//! table entry or sign is used in planning the permutation.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const energy = @import("energy.zig");
const Mesh = @import("mesh.zig");
const Q = @import("algebra.zig").Rational;
const Arc = energy.Arc;
const Layout = energy.Layout;

pub const Options = struct {
    /// If absent use one binary coordinate per step, in increasing order.
    graph: ?Mesh.Graph = null,
    /// Zero selects the smallest admissible power of two.
    degree: usize = 0,
    max_fields: usize = 4_000_000,
    max_segments: usize = 8_000_000,
};

const Settings = struct {
    ports: usize,
    steps: usize,
    congestion: usize,
    degree: usize,
    graph: ?Mesh.Graph,

    fn init(d: usize, o: Options) !Settings {
        if (d < 2 or !math.isPowerOfTwo(d)) return error.InvalidDegree;
        var steps: usize = math.log2_int(usize, d);
        var capacity = d / 2;
        var dirs = try math.ceilPowerOfTwo(usize, steps);
        if (o.graph) |g| {
            if (g.vertices != d or !std.meta.eql(try g.shape.graph(), g)) return error.InvalidGraph;
            steps = g.shape.symbol_bits;
            capacity = g.congestion();
            dirs = g.degree;
        }
        const degree = if (o.degree != 0) o.degree else try math.ceilPowerOfTwo(usize, @max(@as(usize, 4), try math.add(usize, dirs, 1)));
        if (degree < 4 or degree <= dirs or !math.isPowerOfTwo(degree)) return error.InvalidDegree;
        return .{ .ports = d, .steps = steps, .degree = degree, .congestion = capacity, .graph = o.graph };
    }
    fn neighbor(s: Settings, port: usize, i: usize) !usize {
        if (s.graph) |g| {
            if (i < g.degree) return g.step(port, i);
        } else if (i < s.steps) return port ^ (@as(usize, 1) << @intCast(i));
        return (port + 1) % s.ports;
    }

    fn slot(s: Settings, x: usize, y: usize, i: usize) !?usize {
        if (s.graph) |g| return g.route(x, y, i);
        return if (((x ^ y) >> @intCast(i)) & 1 != 0) i else null;
    }

    fn tie(s: Settings, b: *Builder, base: usize, lane: usize, x: usize, y: usize, width: usize) !void {
        var z = x;
        for (0..s.steps) |i| if (try s.slot(x, y, i)) |slot_id| {
            const arc = b.primary + (base * s.ports + z) * (s.degree - 1) + slot_id;
            try b.add(arc, lane, width);
            z = try s.neighbor(z, slot_id);
        };
        if (z != y) return error.InvalidRoute;
    }
};

pub const Segment = struct { arc: usize, lane: usize, offset: usize };

const Builder = struct {
    a: A,
    primary: usize,
    lanes: usize,
    widths: []usize,
    max_segments: usize,
    segments: std.ArrayList(Segment) = .empty,
    fn add(b: *Builder, arc: usize, lane: usize, w: usize) !void {
        if (b.segments.items.len >= b.max_segments) return error.RouteLimit;
        const width = &b.widths[arc * b.lanes + lane];
        try b.segments.append(b.a, .{ .arc = arc, .lane = lane, .offset = width.* });
        width.* = try math.add(usize, width.*, w);
    }
};

pub const Plan = struct {
    arena: std.heap.ArenaAllocator,
    layout: Layout,
    /// One exclusive end per original field, ordered by arc and lane.
    ends: []const usize,
    segments: []const Segment,
    /// Squared energy factor for this exact routing implementation.
    factor: Q,

    pub fn deinit(plan: *Plan) void {
        plan.arena.deinit();
        plan.* = undefined;
    }

    pub fn path(plan: Plan, i: usize) ![]const Segment {
        if (i >= plan.ends.len) return error.InvalidIndex;
        const lo = if (i == 0) 0 else plan.ends[i - 1];
        const hi = plan.ends[i];
        if (lo >= hi or hi > plan.segments.len) return error.InvalidRoute;
        return plan.segments[lo..hi];
    }

    /// Verify the whole permutation independently of the route chooser.
    /// The half-edges of each origin must join in order. Every occupied
    /// bit of every output field must belong to exactly one segment.
    pub fn verify(plan: Plan, a: A, old: Layout) !void {
        const d = try old.degree();
        const out = plan.layout;
        if (old.lanes % d != 0 or out.lanes != old.lanes / d or out.bases != try math.mul(usize, old.bases, d) or
            plan.ends.len != try math.mul(usize, old.arcs.len, old.lanes)) return error.InvalidShape;
        var before = try old.loads(a, 0);
        defer before.deinit();
        var after = try out.loads(a, 0);
        defer after.deinit();
        const filled = try a.alloc(usize, try math.mul(usize, out.arcs.len, out.lanes));
        defer a.free(filled);
        @memset(filled, 0);
        for (old.arcs, 0..) |arc, i| for (arc.widths, 0..) |w, j| {
            var v = arc.from * d + (j % d);
            var y = j / d;
            for (try plan.path(i * old.lanes + j)) |seg| {
                if (seg.arc >= out.arcs.len or seg.lane != y) return error.InvalidRoute;
                const edge = out.arcs[seg.arc];
                if (edge.from != v) return error.InvalidRoute;
                const cursor = &filled[seg.arc * out.lanes + y];
                if (cursor.* != seg.offset) return error.InvalidOffset;
                cursor.* = try math.add(usize, cursor.*, w);
                v = edge.to;
                y ^= edge.shift;
            }
            const dest = j ^ arc.shift;
            if (v != arc.to * d + (dest % d) or y != dest / d) return error.InvalidRoute;
        };
        if (plan.ends[plan.ends.len - 1] != plan.segments.len) return error.InvalidRoute;
        for (out.arcs, 0..) |e, i| if (!std.mem.eql(usize, e.widths, filled[i * out.lanes ..][0..out.lanes])) return error.Uncovered;
        if (plan.factor.num <= 0 or plan.factor.den <= 0) return error.InvalidParameter;
        if (@as(u512, after.y_squared) * @as(u128, @intCast(plan.factor.den)) >
            @as(u512, before.y_squared) * @as(u128, @intCast(plan.factor.num))) return error.EnergyExceeded;
    }

    /// For each bit on the new arcs, return the corresponding original
    /// bit. Entries can repeat along a path. All repeated values must
    /// agree in a valid setting. Free the returned array with a.
    pub fn bitMap(plan: Plan, a: A, old: Layout, limit: usize) ![]usize {
        try plan.verify(a, old);
        const out = plan.layout;
        const start = try a.alloc(usize, try math.mul(usize, out.arcs.len, out.lanes));
        defer a.free(start);
        var num: usize = 0;
        for (out.arcs, 0..) |e, i| for (e.widths, 0..) |w, j| {
            start[i * out.lanes + j] = num;
            num = try math.add(usize, num, w);
            if (num > limit) return error.WidthExceeded;
        };
        const bits = try a.alloc(usize, num);
        errdefer a.free(bits);
        var cursor: usize = 0;
        for (old.arcs, 0..) |arc, i| for (arc.widths, 0..) |w, j| {
            for (try plan.path(i * old.lanes + j)) |seg| {
                const lo = start[seg.arc * out.lanes + seg.lane] + seg.offset;
                for (bits[lo..][0..w], 0..) |*v, t| v.* = cursor + t;
            }
            cursor += w;
        };
        return bits;
    }
};

pub fn compile(a: A, old: Layout, o: Options) !Plan {
    const d = try old.degree();
    const s = try Settings.init(d, o);
    if (old.lanes % d != 0) return error.InvalidLaneCount;
    const lanes = old.lanes / d;
    const bases = try math.mul(usize, old.bases, d);
    const count = try math.mul(usize, bases, s.degree);
    const fields = try math.mul(usize, count, lanes);
    const sources = try math.mul(usize, old.arcs.len, old.lanes);
    if (fields > o.max_fields or sources > o.max_fields or sources > o.max_segments) return error.RouteLimit;
    {
        var loads = try old.loads(a, 0);
        loads.deinit();
    }
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    const tmp = arena.allocator();
    const arcs = try tmp.alloc(Arc, count);
    const widths = try tmp.alloc(usize, fields);
    @memset(widths, 0);
    const used = try a.alloc([2]usize, old.bases);
    defer a.free(used);
    @memset(used, .{ 0, 0 });
    for (old.arcs, 0..) |e, i| {
        arcs[i] = .{ .from = e.from * d + used[e.from][0], .to = e.to * d + used[e.to][1], .shift = e.shift / d, .widths = widths[i * lanes ..][0..lanes] };
        used[e.from][0] += 1;
        used[e.to][1] += 1;
    }
    for (0..bases) |v| for (0..s.degree - 1) |slot| {
        const idx = bases + v * (s.degree - 1) + slot;
        arcs[idx] = .{ .from = v, .to = v / d * d + try s.neighbor(v % d, slot), .shift = 0, .widths = widths[idx * lanes ..][0..lanes] };
    };
    var builder = Builder{ .a = tmp, .primary = bases, .lanes = lanes, .widths = widths, .max_segments = o.max_segments };
    const ends = try tmp.alloc(usize, sources);
    for (old.arcs, 0..) |e, i| for (e.widths, 0..) |w, j| {
        const dest = j ^ e.shift;
        try s.tie(&builder, e.from, j / d, j % d, arcs[i].from % d, w);
        try builder.add(i, j / d, w);
        try s.tie(&builder, e.to, dest / d, arcs[i].to % d, dest % d, w);
        ends[i * old.lanes + j] = builder.segments.items.len;
    };
    const loss = try Q.init(@as(i128, 4) * s.congestion * s.steps, d);
    const plan = Plan{ .arena = arena, .layout = .{ .bases = bases, .lanes = lanes, .arcs = arcs }, .factor = try Q.int(s.degree).mul(try Q.one.add(loss)), .ends = ends, .segments = builder.segments.items };
    try plan.verify(a, old);
    return plan;
}

const ex = std.testing;
fn example(a: A, graph: ?Mesh.Graph) !void {
    var edges: [32]Arc = undefined;
    var widths: [32][32]usize = undefined;
    var total: usize = 0;
    for (&edges, &widths, 0..) |*e, *ws, i| {
        for (ws, 0..) |*w, j| {
            w.* = (i * 11 + j * 7 + 1) % 4;
            total += w.*;
        }
        e.* = .{ .from = i % 2, .to = 1 - i % 2, .shift = (5 * i + 17) % 32, .widths = ws };
    }
    const old = Layout{ .bases = 2, .lanes = 32, .arcs = &edges };
    var plan = try compile(a, old, .{ .graph = graph });
    defer plan.deinit();
    try ex.expectEqual(@as(usize, if (graph != null) 16 else 8), try plan.layout.degree());
    try ex.expectEqual(32, plan.layout.bases);
    try ex.expectEqual(2, plan.layout.lanes);
    const map = try plan.bitMap(a, old, 10000);
    defer a.free(map);
    const counts = try a.alloc(usize, total);
    defer a.free(counts);
    @memset(counts, 0);
    for (map) |bit| counts[bit] += 1;
    var cursor: usize = 0;
    for (&edges, 0..) |arc, i| for (arc.widths, 0..) |w, j| {
        const bits = try plan.path(i * 32 + j);
        for (counts[cursor..][0..w]) |n| try ex.expectEqual(bits.len, n);
        cursor += w;
    };
    try ex.expectError(error.WidthExceeded, plan.bitMap(a, old, map.len - 1));
    const seg = &@constCast(plan.segments)[0];
    seg.offset += 1;
    try ex.expectError(error.InvalidOffset, plan.verify(a, old));
    seg.offset -= 1;
    seg.lane ^= 1;
    try ex.expectError(error.InvalidRoute, plan.verify(a, old));
    seg.lane ^= 1;
    try ex.expectError(error.RouteLimit, compile(a, old, .{ .graph = graph, .max_segments = plan.segments.len - 1 }));
    try ex.expectError(error.InvalidDegree, compile(a, old, .{ .graph = graph, .degree = 3 }));
}

test "degree 16 to 8 with incoming and outgoing ties, XOR translations and zero widths" {
    try example(ex.allocator, null);
}

test "tie reconstruction on the OpenAI word graph" {
    try example(ex.allocator, try (try Mesh.Shape.init(1, 1)).graph());
}
