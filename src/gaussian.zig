//! Gaussian width, boundary flux and the cut integral (§§2,4,7 and Appendix A).
//! Planar integrals use the exact elementary integral on each angular sector.
//! In general dimension, estimators report a standard error.
const std = @import("std");
const geom = @import("geometry.zig");
const Point = geom.Point;
const Plane = geom.Plane;
const Target = @import("shared.zig").Target;
const Tensor = @import("tensor.zig").Tensor;
const layout = @import("layout.zig");
const math = std.math;
const Allocator = std.mem.Allocator;
const finite = @import("algebra.zig").Ops(f64).check;
const tau = 2.0 * math.pi;

pub const Estimate = struct {
    value: f64,
    stderr: f64,
    samples: usize,
};
pub const Moments = struct {
    n: usize = 0,
    mean: f64 = 0,
    m2: f64 = 0,
    pub fn push(self: *Moments, x: f64) !void {
        _ = try finite(x);
        self.n = try math.add(usize, self.n, 1);
        const d = x - self.mean;
        self.mean = try finite(self.mean + d / @as(f64, @floatFromInt(self.n)));
        self.m2 = try finite(self.m2 + d * (x - self.mean));
    }
    pub fn estimate(self: Moments) !Estimate {
        if (self.n < 2) return error.NotEnoughSamples;
        const n: f64 = @floatFromInt(self.n);
        return .{ .value = self.mean, .stderr = @sqrt(@max(0, self.m2) / n / (n - 1)), .samples = self.n };
    }
};

pub const Sector = struct {
    /// Unit vector at the midpoint, strictly inside the open sector up to roundoff.
    direction: Point,
    /// Integral of g on this arc for σ of §7 = direction * mass.
    mass: f64,

    pub fn integral(s: Sector) Point {
        return Plane.scale(s.direction, s.mass);
    }
};
/// Make the chambers cut out by planes normal to the supplied vectors.
pub fn chambers(a: Allocator, normals: []const Point) ![]Sector {
    try Plane.validate(normals);
    var angles: std.ArrayList(f64) = .empty;
    defer angles.deinit(a);
    try angles.appendSlice(a, &.{ 0, math.pi, tau });
    for (normals) |n| {
        if (n[0] == 0 and n[1] == 0) continue;
        const t = math.atan2(n[0], -n[1]);
        const v = if (t < 0) t + math.pi else t;
        try angles.appendSlice(a, &.{ v, v + math.pi });
    }
    std.mem.sort(f64, angles.items, {}, std.sort.asc(f64));
    var sectors: std.ArrayList(Sector) = .empty;
    errdefer sectors.deinit(a);
    for (angles.items[1..], angles.items[0 .. angles.items.len - 1]) |v, u| {
        if (u == v) continue;
        const mid = (u + v) / 2;
        // √(2π) E||g||/(2π) = 1/2 in the plane.
        try sectors.append(a, .{ .direction = .{ @cos(mid), @sin(mid) }, .mass = @sin((v - u) / 2) });
    }
    return sectors.toOwnedSlice(a);
}

/// Every pairwise projection order is fixed within each resulting chamber.
pub fn projectionChambers(a: Allocator, points: []const Point) ![]Sector {
    try Plane.validate(points);
    var normals: std.ArrayList(Point) = .empty;
    defer normals.deinit(a);
    for (points, 0..) |x, i| for (points[0..i]) |y| {
        if (!std.mem.eql(f64, &x, &y)) try normals.append(a, Plane.sub(x, y));
    };
    return chambers(a, normals.items);
}
fn greater(projections: []const f64, i: usize, j: usize) bool {
    return if (projections[i] == projections[j]) i < j else projections[i] > projections[j];
}

pub const SharedCuts = struct {
    target: Target,
    pub fn logRank(self: SharedCuts, _: Allocator, left: []const usize) !f64 {
        return self.target.cutLogRank(left);
    }
};

pub fn DenseCuts(comptime K: type) type {
    return struct {
        tensor: Tensor(K),
        /// For a general tensor this integral need not equal a flat price.
        pub fn logRank(self: @This(), a: Allocator, left: []const usize) !f64 {
            const r = try self.tensor.cutRank(a, left);
            if (r == 0) return error.ZeroTensor;
            return @log2(@as(f64, @floatFromInt(r)));
        }
    };
}
const WidthCuts = struct {
    pub fn logRank(_: WidthCuts, _: Allocator, _: []const usize) !f64 {
        return 1;
    }
};

pub const Rule = enum { cut, greedy };

/// Threshold integral for one direction, with centered coordinates for stability.
fn directional(comptime d: usize, a: Allocator, points: []const [d]f64, g: [d]f64, order: []usize, u: []f64, ctx: anytype, comptime rule: Rule) !f64 {
    const E = geom.Euclidean(d);
    for (points, 0..) |x, i| {
        u[i] = try finite(E.dot(E.sub(x, points[0]), g));
        order[i] = i;
    }
    std.mem.sort(usize, order, u, greater);
    var s: f64 = 0;
    switch (rule) {
        .cut => {
            for (1..order.len) |i| {
                const length = u[order[i - 1]] - u[order[i]];
                if (length == 0) continue;
                s += length * try ctx.logRank(a, order[0..i]);
            }
            return finite(s / 2);
        },
        .greedy => {
            var prefix: f64 = 0;
            for (order, 1..) |j, i| {
                const next = try ctx.logProjection(a, order[0..i]);
                s += (next - prefix) * u[j];
                prefix = next;
            }
            return finite(s);
        },
    }
}

/// Rule .cut uses ctx.logRank(allocator,left) in bits. Rule .greedy uses
/// ctx.logProjection(allocator,prefix) = log₂ |π_prefix C| (A.4).
pub fn planar(a: Allocator, points: []const Point, ctx: anytype, comptime rule: Rule) !f64 {
    if (points.len == 0) return error.EmptySet;
    const sectors = try projectionChambers(a, points);
    defer a.free(sectors);
    const order = try a.alloc(usize, points.len);
    defer a.free(order);
    const u = try a.alloc(f64, points.len);
    defer a.free(u);
    var sum: f64 = 0;
    for (sectors) |sector| {
        const z = try directional(2, a, points, sector.direction, order, u, ctx, rule);
        sum += sector.mass * z;
    }
    return finite(sum);
}

pub fn sample(comptime d: usize, a: Allocator, points: []const [d]f64, ctx: anytype, comptime rule: Rule, trials: usize, seed: u64) !Estimate {
    if (points.len == 0) return error.EmptySet;
    try geom.Euclidean(d).validate(points);
    var rng = std.Random.DefaultPrng.init(seed);
    const order = try a.alloc(usize, points.len);
    defer a.free(order);
    const u = try a.alloc(f64, points.len);
    defer a.free(u);
    var stats = Moments{};
    for (0..trials) |_| {
        var g: [d]f64 = undefined;
        for (&g) |*v| v.* = rng.random().floatNorm(f64);
        const val = try directional(d, a, points, g, order, u, ctx, rule);
        try stats.push(@sqrt(tau) * val);
    }
    return stats.estimate();
}

pub fn meanWidth(comptime d: usize, a: Allocator, points: []const [d]f64, trials: usize, seed: u64) !Estimate {
    return sample(d, a, points, WidthCuts{}, .cut, trials, seed);
}

/// Check that signed support projects bijectively onto all incoming words (§7).
pub fn determining(a: Allocator, b: Tensor(i64), incoming: []const usize) !bool {
    try layout.checkSet(b.dims.len, incoming);
    var n: usize = 1;
    for (incoming) |i| n *= b.dims[i];
    if (n != b.supportSize()) return false;
    const marked = try a.alloc(bool, n);
    defer a.free(marked);
    @memset(marked, false);
    const coords = try a.alloc(usize, b.dims.len);
    defer a.free(coords);
    for (b.data, 0..) |v, i| {
        if (v == 0) continue;
        if (v != 1 and v != -1) return false;
        try layout.decode(b.dims, i, coords);
        var k: usize = 0;
        for (incoming) |s| k = k * b.dims[s] + coords[s];
        if (marked[k]) return false;
        marked[k] = true;
    }
    return true;
}

/// Each chamber has its own list of determining legs. The order is the
/// counterclockwise order returned by chambers(), split also at 0 and π.
pub fn flux(a: Allocator, b: Tensor(i64), points: []const Point, normals: []const Point, incoming: []const []const usize) !f64 {
    if (points.len != b.dims.len or points.len == 0) return error.InvalidShape;
    try Plane.validate(points);
    const sectors = try chambers(a, normals);
    defer a.free(sectors);
    if (sectors.len != incoming.len) return error.InvalidShape;
    var s: f64 = 0;
    for (sectors, incoming) |sector, legs| {
        if (!try determining(a, b, legs)) return error.NotDetermining;
        for (legs) |j| {
            const diff = Plane.sub(points[j], points[0]);
            s += @log2(@as(f64, @floatFromInt(b.dims[j]))) * Plane.dot(diff, sector.integral());
        }
    }
    return finite(s);
}

test "Gaussian cuts agree with the hull formula on overlapping labels and repeated sites" {
    const a = std.testing.allocator;
    const t = Target{ .sites = 5, .labels = &.{
        .{ .sites = &.{ 0, 1, 2, 3, 4 }, .dim = 2 }, .{ .sites = &.{ 3, 1, 0 }, .dim = 2 }, .{ .sites = &.{2}, .dim = 3 },
    } };
    const points = &[_]Point{ .{ -1, 0 }, .{ 2, 1 }, .{ 2, 3 }, .{ -1, 4 }, .{ 2, 3 } };
    const p = try t.prices(a, points);
    const analytic = try planar(a, points, SharedCuts{ .target = t }, .cut);
    try std.testing.expectApproxEqAbs(p.weight, analytic, 1e-12);
    var y = try t.dense(i64, a);
    defer y.deinit();
    const dense = try planar(a, points, DenseCuts(i64){ .tensor = y }, .cut);
    try std.testing.expectApproxEqAbs(p.weight, dense, 1e-12);
}

test "mean width of a 3D cube and normalizing constant" {
    const a = std.testing.allocator;
    var xs: [8][3]f64 = undefined;
    for (&xs, 0..) |*x, i| for (x, 0..) |*v, j| {
        v.* = @floatFromInt((i >> @intCast(j)) & 1);
    };
    const est = try meanWidth(3, a, &xs, 12000, 3);
    try std.testing.expectApproxEqAbs(@as(f64, 3), est.value, 5 * est.stderr);
    try std.testing.expect(est.stderr > 0 and est.stderr < 0.02);
    try std.testing.expectError(error.NotEnoughSamples, meanWidth(3, a, &xs, 1, 5));
}

test "boundary flux for a signed wire" {
    const a = std.testing.allocator;
    var b = try Tensor(i64).fromSlice(a, &.{ 2, 2 }, &.{ -1, 0, 0, 1 });
    defer b.deinit();
    const xs = &[_]Point{ .{ -1, 0 }, .{ 1, 0 } };
    const normals = &[_]Point{.{ 1, 0 }};
    try std.testing.expectApproxEqAbs(@as(f64, 2), try flux(a, b, xs, normals, &.{ &.{1}, &.{0}, &.{0}, &.{1} }), 1e-14);
    try std.testing.expectError(error.NotDetermining, flux(a, b, xs, normals, &.{ &.{}, &.{0}, &.{0}, &.{1} }));
}
