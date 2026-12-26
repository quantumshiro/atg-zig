//! Appendix B.4–5. Supports of scored bodies in R^d × R.
const std = @import("std");
const alg = @import("algebra.zig");
const exterior = @import("exterior.zig");
const gauss = @import("gaussian.zig");
const geo = @import("geometry.zig");
const Matrix = @import("matrix.zig").Matrix;
const math = std.math;
const Allocator = std.mem.Allocator;
const finite = alg.Ops(f64).check;

pub fn Placement(comptime d: usize) type {
    return struct {
        const Self = @This();
        const E = geo.Euclidean(d);
        point: [d]f64 = @splat(0),
        score: f64 = 0,

        pub fn weight(self: Self, z: [d]f64) !f64 {
            return finite(E.dot(self.point, z) + self.score);
        }

        pub fn plus(self: Self, other: Self) !Self {
            const p = E.add(self.point, other.point);
            try E.validate(&.{p});
            return .{ .point = p, .score = try finite(self.score + other.score) };
        }

        fn spatial(self: Self) !f64 {
            _ = try finite(self.score);
            try E.validate(&.{self.point});
            return finite(E.norm(self.point));
        }
    };
}

pub fn Segment(comptime d: usize) type {
    return struct {
        const Self = @This();
        const E = geo.Euclidean(d);
        first: Placement(d) = .{},
        second: Placement(d),

        pub fn height(self: Self, z: [d]f64) !f64 {
            return @max(try self.first.weight(z), try self.second.weight(z));
        }

        /// Expected support, by the unit logistic projection on the
        /// displacement between the endpoints. Vertical segments are allowed.
        pub fn value(self: Self) !f64 {
            try E.validate(&.{ self.first.point, self.second.point });
            return exterior.logistic.pair(E.dist(self.first.point, self.second.point), self.first.score, self.second.score);
        }
    };
}

/// Convex hull of vertices, plus the listed segments, plus the ball of
/// the given radius. The ball lives in the full space of point-score pairs.
/// The slices are borrowed. The default hull is the origin.
pub fn Body(comptime d: usize) type {
    return struct {
        const Self = @This();
        const E = geo.Euclidean(d);
        vertices: []const Placement(d) = &.{.{}},
        segments: []const Segment(d) = &.{},
        ball: f64 = 0,

        /// h_K(z,1). The same z must be used for all simultaneous supports.
        pub fn height(self: Self, z: [d]f64) !f64 {
            if (self.vertices.len == 0) return error.EmptySet;
            if (try finite(self.ball) < 0) return error.InvalidParameter;
            var top: f64 = -math.inf(f64);
            for (self.vertices) |p| top = @max(top, try p.weight(z));
            for (self.segments) |s| top += try s.height(z);
            if (self.ball != 0) top += self.ball * math.hypot(E.norm(z), 1);
            return finite(top);
        }

        /// Euclidean radius bound for the spatial projections. Scores
        /// do not enter this Lipschitz estimate.
        pub fn spatialRadius(self: Self) !f64 {
            if (self.vertices.len == 0) return error.EmptySet;
            if (try finite(self.ball) < 0) return error.InvalidParameter;
            var bound: f64 = 0;
            for (self.vertices) |p| bound = @max(bound, try p.spatial());
            for (self.segments) |s| bound += @max(try s.first.spatial(), try s.second.spatial());
            return finite(bound + self.ball);
        }
    };
}

/// Pointwise maximum-basis integrand. Scratch supplies one weight per column.
pub fn maximum(comptime d: usize, b: exterior.Bases, bodies: []const Body(d), z: [d]f64, scratch: []f64) !f64 {
    if (bodies.len != b.columns or scratch.len != b.columns) return error.InvalidShape;
    for (scratch, bodies) |*w, p| w.* = try p.height(z);
    return b.maximum(scratch);
}

/// If each column receives a common summand, add its scalar value r times.
/// This works with pointwise supports and with their expectations.
pub fn addCommon(rank: usize, value: f64, scalar: f64) !f64 {
    return finite(value + @as(f64, @floatFromInt(rank)) * scalar);
}

/// Exact integral formula in real arithmetic for a translated zonotope.
pub fn zonotope(comptime d: usize, origin: Placement(d), segments: []const Segment(d)) !f64 {
    _ = try origin.spatial();
    var value = origin.score;
    for (segments) |s| value = try finite(value + try s.value());
    return value;
}

/// Supply each labelled column at every vertex of its own polygon.
/// A basis uses at most one copy. Integrate the resulting upper envelope
/// in one spatial dimension, with no sampling.
pub fn line(comptime K: type, a: Allocator, v: Matrix(K), polygons: []const []const Placement(1)) !f64 {
    if (polygons.len != v.cols) return error.InvalidShape;
    var count: usize = 0;
    for (polygons) |p| {
        if (p.len == 0) return error.EmptySet;
        count = try math.add(usize, count, p.len);
    }
    var expanded = try Matrix(K).init(a, v.rows, count);
    defer expanded.deinit();
    const x = try a.alloc(f64, count);
    defer a.free(x);
    const t = try a.alloc(f64, count);
    defer a.free(t);
    var i: usize = 0;
    for (polygons, 0..) |p, j| {
        for (p) |q| {
            x[i] = q.point[0];
            t[i] = q.score;
            for (0..v.rows) |r| expanded.set(r, i, v.get(r, j));
            i += 1;
        }
    }
    var b = try exterior.Bases.init(K, a, expanded);
    defer b.deinit();
    return b.scoredLine(a, x, t);
}

/// Integrate arbitrary represented bodies using a shared opposite pair
/// in each trial. The radius here is measured about the spatial origin.
pub fn scored(comptime d: usize, a: Allocator, b: exterior.Bases, bodies: []const Body(d), pairs: usize, terms: usize, seed: u64) !exterior.LogisticEstimate {
    if (bodies.len != b.columns) return error.InvalidShape;
    if (pairs < 2 or terms == 0) return error.InvalidParameter;
    var radius: f64 = 0;
    for (bodies) |p| radius = @max(radius, try p.spatialRadius());
    const w = try a.alloc(f64, b.columns);
    defer a.free(w);
    var noise = try exterior.logistic.Noise.init(a, terms);
    defer noise.deinit();
    var rng = std.Random.DefaultPrng.init(seed);
    var stats = gauss.Moments{};
    for (0..pairs) |_| {
        const z = try noise.draw(d, rng.random());
        const x = try maximum(d, b, bodies, z, w);
        const y = try maximum(d, b, bodies, geo.Euclidean(d).scale(z, -1), w);
        try stats.push(x / 2 + y / 2);
    }
    const bounds = try exterior.logistic.ErrorBounds.init(b.rank, d, radius, terms);
    return .{ .estimate = try stats.estimate(), .trial_stddev_bound = bounds.trial_stddev, .tail_bias_bound = bounds.bias };
}

test "B.4 a common zonotope adds r times its scalar value" {
    const t = std.testing;
    const a = t.allocator;
    var v = try Matrix(i64).fromSlice(a, 2, 3, &.{ 1, 0, 1, 0, 1, 1 });
    defer v.deinit();
    const p = [_]Placement(1){ .{ .point = .{0}, .score = 1 }, .{ .point = .{1} }, .{ .point = .{-1}, .score = 2 } };
    const s = Segment(1){ .second = .{ .point = .{2}, .score = -1 } };
    var polygons: [3][2]Placement(1) = undefined;
    for (p, &polygons) |x, *q| q.* = .{ x, try x.plus(s.second) };
    const base = try line(i64, a, v, &.{ p[0..1], p[1..2], p[2..3] });
    const raised = try line(i64, a, v, &.{ &polygons[0], &polygons[1], &polygons[2] });
    try t.expectApproxEqAbs(try addCommon(2, base, try zonotope(1, .{}, &.{s})), raised, 1e-13);
    try t.expectError(error.EmptySet, line(i64, a, v, &.{ p[0..1], &.{}, p[1..] }));
    var b = try exterior.Bases.init(i64, a, v);
    defer b.deinit();
    var bodies: [3]Body(1) = undefined;
    for (&bodies, 0..) |*h, i| h.* = .{ .vertices = p[i..][0..1], .segments = &.{s} };
    const sim = try scored(1, a, b, &bodies, 1024, 64, 117);
    const interval = try sim.confidence(0.1);
    try t.expect(interval.lower <= raised and raised <= interval.upper);
    var w: [3]f64 = undefined;
    const old = try maximum(1, b, &bodies, .{2}, &w);
    for (&bodies) |*h| h.ball = 1.5;
    try t.expectApproxEqAbs(try addCommon(2, old, 1.5 * @sqrt(5.0)), try maximum(1, b, &bodies, .{2}, &w), 1e-14);
}

test "B.5 vertical segments, zero dimension, balls and empty hulls" {
    const t = std.testing;
    const a = t.allocator;
    const s = Segment(0){ .first = .{ .score = 2 }, .second = .{ .score = 1 } };
    try t.expectEqual(2.0, try s.value());
    const h = Body(0){ .segments = &.{s}, .ball = 3 };
    try t.expectEqual(5.0, try h.height(.{}));
    var v = try Matrix(i64).fromSlice(a, 1, 1, &.{1});
    defer v.deinit();
    var b = try exterior.Bases.init(i64, a, v);
    defer b.deinit();
    const result = try scored(0, a, b, &.{h}, 2, 1, 777);
    try t.expectEqual(5.0, result.estimate.value);
    try t.expectEqual(0.0, result.tail_bias_bound);
    try t.expectError(error.InvalidParameter, (Body(2){ .ball = -0.5 }).height(.{ 0, 0 }));
    try t.expectError(error.EmptySet, (Body(0){ .vertices = &.{} }).height(.{}));
    try t.expectError(error.InvalidShape, scored(0, a, b, &.{}, 2, 1, 777));
    try t.expectError(error.NonFinite, (Body(1){ .vertices = &.{.{ .score = math.nan(f64) }} }).spatialRadius());
}
