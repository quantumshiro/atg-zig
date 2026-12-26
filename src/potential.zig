//! Convex potential for local distance probes (§12–13). The first n
//! coordinates are data distances. Remaining coordinates are tile-major
//! signed distances, ordered +e₁, -e₁, +e₂, -e₂, ... for each tile.
pub const probes = @import("probe.zig");
const std = @import("std");
const math = std.math;
const finite = @import("algebra.zig").Ops(f64).check;
fn real(x: anytype) f64 {
    return @floatFromInt(x);
}
fn sq(x: f64) f64 {
    return x * x;
}
fn scale(s: f64) !void {
    if (!(s > 0 and s <= 1)) return error.InvalidScale;
}

pub const Parameters = struct {
    n: usize,
    k: usize,
    w: u8,
    m: f64,
    c0: f64,
    p0: f64,
    stages: usize,
    tiles: usize,
    count: usize,
    t: f64,
    t0: f64,
    pub fn init(n: usize, k: usize, w: u8, m: usize, p0: f64) !Parameters {
        if (n == 0 or k == 0 or m == 0 or w == 0 or w >= @bitSizeOf(usize) or try finite(p0) <= 1) return error.InvalidParameter;
        const inv_t = @as(usize, 1) << @intCast(w);
        const stages = try math.add(usize, try math.mul(usize, 18, inv_t - 1), 1);
        const tiles = try math.mul(usize, stages, n);
        const count = try math.add(usize, n, try math.mul(usize, try math.mul(usize, 2, k), tiles));
        const t = 1 / real(inv_t);
        const c0 = 1 / (sq(sq(real(w))) * (sq(real(stages)) + 2 * real(k) * real(stages) * sq(real(m) + 1)));
        return .{ .n = n, .k = k, .w = w, .m = real(m), .c0 = c0, .p0 = p0, .stages = stages, .tiles = tiles, .count = count, .t = t, .t0 = t * t };
    }

    pub fn chainLength(p: Parameters) !usize {
        return std.math.cast(usize, try math.mul(u256, 32 * @as(u256, p.k), @as(u256, 1) << @intCast(2 * p.w))) orelse error.Overflow;
    }
    pub fn padding(p: Parameters, probe_count: usize) f64 {
        return math.pow(f64, p.t, p.p0) * real(probe_count) / real(p.n);
    }
    pub fn j(p: Parameters, s: f64) !f64 {
        try scale(s);
        return @min(1 / s, 1 / sq(sq(p.t0))) / sq(real(p.w));
    }
    pub fn integralJ(p: Parameters) f64 {
        return (1 + 8 * real(p.w) * math.ln2) / sq(real(p.w));
    }
    fn hinge(p: Parameters) f64 {
        return 1 / (sq(sq(real(p.w))) * real(p.stages) * sq(p.t0));
    }
    fn check(p: Parameters, i: usize, x: f64) !void {
        if (i >= p.count) return error.InvalidIndex;
        if (!(x >= 0 and x <= if (i < p.n) real(p.stages) else p.m + 1)) return error.OutsideBox;
    }
    /// Numerator of f, i.e. normalized only after summing over coordinates.
    fn term(p: Parameters, i: usize, x: f64) f64 {
        return p.c0 * sq(x) + if (i < p.n) @as(f64, 0) else p.hinge() * sq(@max(0, x - p.m));
    }
    pub fn gradient(p: Parameters, i: usize, x: f64) !f64 {
        try p.check(i, x);
        return 2 * (p.c0 * x + if (i < p.n) @as(f64, 0) else p.hinge() * @max(0, x - p.m));
    }
    pub fn value(p: Parameters, x: []const f64) !f64 {
        if (x.len != p.count) return error.InvalidShape;
        var total: f64 = 0;
        for (x, 0..) |v, i| {
            try p.check(i, v);
            total += p.term(i, v);
        }
        return finite(total / real(p.n));
    }
    pub fn excess(p: Parameters, s: f64, x: []const f64) !f64 {
        const e = try p.value(x) - try p.j(s);
        if (s != 1) return e;
        var m: f64 = 0;
        for (x[0..p.n]) |v| m += v;
        return @max(e, m / real(p.n) - 1);
    }
    /// D_f(y,x) evaluated without subtracting three nearly equal totals.
    pub fn divergence(p: Parameters, y: []const f64, x: []const f64) !f64 {
        if (y.len != p.count or x.len != p.count) return error.InvalidShape;
        var total: f64 = 0;
        for (y, x, 0..) |v, u, i| {
            try p.check(i, v);
            try p.check(i, u);
            total += p.c0 * sq(v - u);
            if (i < p.n) continue;
            const change = if (u <= p.m) sq(@max(v - p.m, 0)) else if (v >= p.m) sq(v - u) else (u - p.m) * (u - p.m + 2 * (p.m - v));
            total += p.hinge() * change;
        }
        return finite(total / real(p.n));
    }
    pub fn margin(p: Parameters, s: f64, x: []const f64, y: []const f64, probe_count: usize) !f64 {
        try scale(s);
        return s / 2 * try p.divergence(y, x) - p.padding(probe_count);
    }

    pub fn maximizer(p: Parameters, i: usize, z: f64, s: f64) !f64 {
        if (i >= p.count or try finite(z) < 0) return error.InvalidDemand;
        try scale(s);
        const slope = z / (2 * s);
        if (i < p.n) return @min(real(p.stages), slope / p.c0);
        if (slope <= p.m * p.c0) return slope / p.c0;
        return p.m + @min(1, (slope - p.m * p.c0) / (p.c0 + p.hinge()));
    }
    /// Write the unique maximizer and return Fs(z).
    pub fn maximize(p: Parameters, z: []const f64, s: f64, out: []f64) !f64 {
        if (z.len != p.count or out.len != p.count) return error.InvalidShape;
        try scale(s);
        var total: f64 = 0;
        for (z, out, 0..) |v, *x, i| {
            x.* = try p.maximizer(i, v, s);
            total += v * x.* - s * p.term(i, x.*);
        }
        return finite(total / real(p.n));
    }
    /// First eligible mark at a tile in Theorem 12.1. Direction indexes
    /// correspond to pairs of positive and negative coordinate axes.
    pub fn mark(p: Parameters, s: f64, signed: []const f64) !?usize {
        if (signed.len != 2 * p.k) return error.InvalidShape;
        try scale(s);
        var choice: ?usize = null;
        for (signed, 0..) |v, j_| {
            try p.check(p.n + j_, v);
            if (choice == null and s * sq(@max(0, v - p.m) / p.t0) >= 1 / (4 * real(p.k))) choice = j_;
        }
        return choice;
    }
    pub fn marks(p: Parameters, s: f64, x: []const f64, out: []?usize) !void {
        if (x.len != p.count or out.len != p.tiles) return error.InvalidShape;
        for (out, 0..) |*v, i| v.* = try p.mark(s, x[p.n + i * 2 * p.k ..][0 .. 2 * p.k]);
    }
};

/// An explicit constraint is an equality for a catalyst or demand, and
/// an upper bound for a core link or probe. Vertices use ball-local indices.
pub const Constraint = struct { u: usize, v: usize, cap: f64, equality: bool };
const Metric = @import("energy.zig").Metric;
pub fn violation(metric: Metric, constraints: []const Constraint) !f64 {
    var max: f64 = 0;
    for (constraints) |c| {
        if (try finite(c.cap) < 0) return error.InvalidCap;
        const diff = try metric.get(c.u, c.v) - c.cap;
        max = @max(max, if (c.equality) @abs(diff) else diff);
    }
    return max;
}
/// Finite advice table plus the zero metric. The result is an upper bound
/// on discrepancy if all supplied metrics are admissible modular metrics.
pub fn discrepancy(metrics: []const Metric, constraints: []const Constraint) !f64 {
    var best: f64 = 0;
    for (constraints) |c| {
        if (try finite(c.cap) < 0) return error.InvalidCap;
        if (c.equality) best = @max(best, c.cap);
    }
    for (metrics) |metric| best = @min(best, try violation(metric, constraints));
    return best;
}

/// A maximal packing of directed, tile-disjoint chains. Neighbours are the
/// next tiles whose inputs can be reached by a fixed join. Use separate
/// adjacency lists for separate groups. The returned flat list is owned by
/// the caller and has whole blocks of chain_length entries.
pub fn chains(a: std.mem.Allocator, marks: []const ?usize, joins: []const []const usize, chain_length: usize) ![]usize {
    if (marks.len != joins.len or chain_length == 0) return error.InvalidShape;
    for (joins) |row| for (row) |x| if (x >= marks.len) return error.InvalidIndex;
    if (chain_length > marks.len) return a.alloc(usize, 0);
    const path = try a.alloc(usize, chain_length);
    defer a.free(path);
    const offsets = try a.alloc(usize, chain_length);
    defer a.free(offsets);
    const used = try a.alloc(bool, marks.len);
    defer a.free(used);
    @memset(used, false);
    var result: std.ArrayList(usize) = .empty;
    errdefer result.deinit(a);
    for (marks, 0..) |mark, i| {
        if (mark == null or used[i]) continue;
        var depth: usize = 1;
        path[0] = i;
        offsets[0] = 0;
        used[i] = true;
        while (depth != 0) {
            if (depth == chain_length) {
                try result.appendSlice(a, path);
                break;
            }
            const top = path[depth - 1];
            const row = joins[top];
            const cursor = &offsets[depth - 1];
            if (cursor.* == row.len) {
                used[top] = false;
                depth -= 1;
                continue;
            }
            const next = row[cursor.*];
            cursor.* += 1;
            if (used[next] or marks[next] != mark) continue;
            path[depth] = next;
            offsets[depth] = 0;
            used[next] = true;
            depth += 1;
        }
    }
    return result.toOwnedSlice(a);
}

test {
    _ = probes;
}

test "normalized gradient, hinges on both sides, maximum and scaling" {
    const p = try Parameters.init(2, 1, 1, 10, 1.25);
    try std.testing.expectEqual(19, p.stages);
    try std.testing.expectEqual(128, try p.chainLength());
    var x: [78]f64 = @splat(10.5);
    x[0] = 0;
    x[1] = 2;
    var y: [78]f64 = @splat(9.5);
    y[0] = 1;
    y[1] = 3;
    x[6] = 9;
    y[6] = 11;
    var first: f64 = 0;
    var z: [78]f64 = undefined;
    for (x, y, 0..) |u, v, i| {
        z[i] = try p.gradient(i, u);
        first += z[i] * (v - u) / 2;
    }
    try std.testing.expectApproxEqAbs(try p.value(&y) - try p.value(&x) - first, try p.divergence(&y, &x), 1e-11);
    try std.testing.expect(try p.margin(1, &x, &y, 1) > 0);
    var out: [78]f64 = undefined;
    const f = try p.maximize(&z, 1, &out);
    for (x, out) |u, v| try std.testing.expectApproxEqAbs(u, v, 1e-12);
    for (&z) |*v| v.* *= 0.5;
    try std.testing.expectApproxEqAbs(f / 2, try p.maximize(&z, 0.5, &out), 1e-12);
    try std.testing.expectEqual(19, try p.maximizer(0, 100, 1));
    try std.testing.expectEqual(11, try p.maximizer(2, 100, 1));
    try std.testing.expectApproxEqAbs(1 + 8 * math.ln2, p.integralJ(), 1e-14);
    try std.testing.expect(try p.excess(1, &x) > 0);
    var marks: [38]?usize = undefined;
    try p.marks(1, &x, &marks);
    try std.testing.expectEqual(1, marks[2].?);
}
test "directed probe chains backtrack around cycles without reusing tiles" {
    const a = std.testing.allocator;
    const list = try chains(a, &.{ 0, 0, 0, 0, 1, 1, 1, null }, &.{ &.{ 1, 2 }, &.{0}, &.{3}, &.{1}, &.{6}, &.{}, &.{5}, &.{} }, 3);
    defer a.free(list);
    try std.testing.expectEqualSlices(usize, &.{ 0, 2, 3, 4, 6, 5 }, list);
    const m = Metric{ .n = 2, .data = &.{ 0, 3, 3, 0 } };
    try std.testing.expectEqual(1, try discrepancy(&.{m}, &.{ .{ .u = 0, .v = 1, .cap = 4, .equality = true }, .{ .u = 0, .v = 1, .cap = 2, .equality = false } }));
}
