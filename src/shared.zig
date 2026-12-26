//! Products of shared indices, including wires. A Target borrows its labels
//! and site lists. At each point labels are packed in their given order.
const std = @import("std");
const alg = @import("algebra.zig");
const geo = @import("geometry.zig");
const layout = @import("layout.zig");
const Tensor = @import("tensor.zig").Tensor;
const Allocator = std.mem.Allocator;
const math = std.math;
const Point = geo.Point;
const finite = alg.Ops(f64).check;

pub const Label = struct {
    sites: []const usize,
    dim: usize,

    pub fn bits(l: Label) f64 {
        return @log2(@as(f64, @floatFromInt(l.dim)));
    }
    pub fn crosses(l: Label, left: []const usize) bool {
        const inside = layout.contains(left, l.sites[0]);
        for (l.sites[1..]) |i| if (layout.contains(left, i) != inside) return true;
        return false;
    }
};

/// Prices are in bits times distance. Star cost minus weight is an upper
/// estimate of χ, so it can safely replace χ in the direction of (8.1).
pub const Prices = struct {
    weight: f64,
    width: f64,
    diameter: f64,
    log_entries: f64,
    log_support: f64,
    star: geo.Median,

    pub fn chiUpper(p: Prices) f64 {
        return @max(0, p.star.cost - p.weight);
    }
};

pub const Target = struct {
    sites: usize,
    labels: []const Label,

    pub fn validate(t: Target) !void {
        if (t.sites == 0) return error.EmptySet;
        for (t.labels) |l| {
            if (l.dim == 0) return error.InvalidDimension;
            if (l.sites.len == 0) return error.EmptySet;
            try layout.checkSet(t.sites, l.sites);
        }
    }
    pub fn dimensions(t: Target, a: Allocator) ![]usize {
        try t.validate();
        const dims = try a.alloc(usize, t.sites);
        errdefer a.free(dims);
        @memset(dims, 1);
        for (t.labels) |l| for (l.sites) |s| {
            dims[s] = try math.mul(usize, dims[s], l.dim);
        };
        return dims;
    }
    pub fn supportSize(t: Target) !usize {
        try t.validate();
        var n: usize = 1;
        for (t.labels) |l| n = try math.mul(usize, n, l.dim);
        return n;
    }
    /// Theorem 2.1, including the rank-one convention on a trivial cut.
    pub fn cutRank(t: Target, left: []const usize) !usize {
        try t.validate();
        try layout.checkSet(t.sites, left);
        var n: usize = 1;
        for (t.labels) |l| {
            if (l.crosses(left)) n = try math.mul(usize, n, l.dim);
        }
        return n;
    }
    pub fn cutLogRank(t: Target, left: []const usize) !f64 {
        try t.validate();
        try layout.checkSet(t.sites, left);
        var bits: f64 = 0;
        for (t.labels) |l| {
            if (l.crosses(left)) bits += l.bits();
        }
        return bits;
    }

    /// Compute one consistent tuple of local indices. Invertible on support.
    pub fn assign(t: Target, symbols: []const usize, coords: []usize) !void {
        try t.validate();
        if (symbols.len != t.labels.len or coords.len != t.sites) return error.InvalidShape;
        @memset(coords, 0);
        for (t.labels, symbols) |l, v| {
            if (v >= l.dim) return error.InvalidIndex;
            for (l.sites) |i| coords[i] = try math.add(usize, try math.mul(usize, coords[i], l.dim), v);
        }
    }

    /// Pointwise product of agreement predicates, independent of dense().
    pub fn entry(t: Target, a: Allocator, coords: []const usize) !u1 {
        try t.validate();
        if (coords.len != t.sites) return error.InvalidShape;
        const rest = try a.dupe(usize, coords);
        defer a.free(rest);
        var ok = true;
        var j = t.labels.len;
        while (j > 0) {
            j -= 1;
            const l = t.labels[j];
            const v = rest[l.sites[0]] % l.dim;
            for (l.sites) |s| {
                ok = ok and rest[s] % l.dim == v;
                rest[s] /= l.dim;
            }
        }
        for (rest) |i| if (i != 0) return error.InvalidIndex;
        return @intFromBool(ok);
    }

    pub fn dense(t: Target, comptime K: type, a: Allocator) !Tensor(K) {
        const dims = try t.dimensions(a);
        defer a.free(dims);
        var out = try Tensor(K).init(a, dims);
        errdefer out.deinit();
        const coords = try a.alloc(usize, t.sites);
        defer a.free(coords);
        const symbols = try a.alloc(usize, t.labels.len);
        defer a.free(symbols);
        for (0..try t.supportSize()) |i| {
            var k = i;
            var j = t.labels.len;
            while (j > 0) {
                j -= 1;
                symbols[j] = k % t.labels[j].dim;
                k /= t.labels[j].dim;
            }
            try t.assign(symbols, coords);
            try out.set(coords, alg.Ops(K).one);
        }
        return out;
    }

    /// Evaluate w(Y), Δ(S), diameter and the geometric bound in (8.1)
    /// without forming the tensor, even when the dimensions overflow usize.
    pub fn prices(t: Target, a: Allocator, points: []const Point) !Prices {
        try t.validate();
        if (t.sites != points.len) return error.InvalidShape;
        const weights = try a.alloc(f64, t.sites);
        defer a.free(weights);
        @memset(weights, 0);
        const subset = try a.alloc(Point, t.sites);
        defer a.free(subset);
        var w: f64 = 0;
        var entries: f64 = 0;
        var support: f64 = 0;
        for (t.labels) |l| {
            const bits = l.bits();
            for (l.sites, 0..) |s, i| {
                weights[s] += bits;
                subset[i] = points[s];
            }
            w += bits * try geo.delta(a, subset[0..l.sites.len]);
            entries += bits * @as(f64, @floatFromInt(l.sites.len));
            support += bits;
        }
        return .{ .weight = try finite(w), .width = try geo.delta(a, points), .diameter = try geo.Plane.diameter(points), .log_entries = entries, .log_support = support, .star = try geo.geometricMedian(points, weights, 1e-12, 1000) };
    }
};

test "overlapping and internal labels, all cut ranks computed two ways" {
    const a = std.testing.allocator;
    const t = Target{ .sites = 4, .labels = &.{
        .{ .sites = &.{ 0, 2, 1 }, .dim = 2 }, .{ .sites = &.{ 1, 3 }, .dim = 3 }, .{ .sites = &.{2}, .dim = 2 }, .{ .sites = &.{1}, .dim = 1 },
    } };
    var y = try t.dense(i64, a);
    defer y.deinit();
    try std.testing.expectEqualSlices(usize, &.{ 2, 6, 4, 3 }, y.dims);
    try std.testing.expectEqual(12, y.supportSize());
    var coords: [4]usize = undefined;
    for (y.data, 0..) |x, i| {
        try layout.decode(y.dims, i, &coords);
        try std.testing.expectEqual(x, try t.entry(a, &coords));
    }
    for (0..16) |cut| {
        var len: usize = 0;
        for (0..4) |j| {
            if (cut & (@as(usize, 1) << @intCast(j)) != 0) {
                coords[len] = j;
                len += 1;
            }
        }
        const left = coords[0..len];
        try std.testing.expectEqual(try t.cutRank(left), try y.cutRank(a, left));
    }
}
test "unit equilateral shared bit and powers beyond dense storage" {
    const a = std.testing.allocator;
    const triangle = &[_]Point{ .{ 0, 0 }, .{ 1, 0 }, .{ 0.5, @sqrt(3.0) / 2.0 } };
    const labels = [_]Label{.{ .sites = &.{ 0, 1, 2 }, .dim = 2 }} ** 100;
    const t = Target{ .sites = 3, .labels = &labels };
    const p = try t.prices(a, triangle);
    try std.testing.expectApproxEqAbs(@as(f64, 150), p.weight, 1e-10);
    try std.testing.expectEqual(@as(f64, 300), p.log_entries);
    try std.testing.expectEqual(@as(f64, 100), try t.cutLogRank(&.{1}));
    try std.testing.expectError(error.Overflow, t.cutRank(&.{1}));
    try std.testing.expectApproxEqAbs(@as(f64, 100 * @sqrt(3.0) - 150), p.chiUpper(), 1e-10);
}
