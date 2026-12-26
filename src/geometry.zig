//! Euclidean placements, planar half-perimeters and transport costs.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const finite = @import("algebra.zig").Ops(f64).check;
pub const Point = [2]f64;
pub const Plane = Euclidean(2);

pub fn Euclidean(comptime dim: usize) type {
    return struct {
        pub const V = [dim]f64;
        pub const origin: V = @splat(0);
        pub fn validate(xs: []const V) !void {
            for (xs) |v| for (v) |x| {
                _ = try finite(x);
            };
        }
        pub fn dot(x: V, y: V) f64 {
            var s: f64 = 0;
            for (x, y) |a, b| s = @mulAdd(f64, a, b, s);
            return s;
        }
        pub fn add(x: V, y: V) V {
            var z: V = undefined;
            for (x, y, &z) |a, b, *c| c.* = a + b;
            return z;
        }
        pub fn sub(x: V, y: V) V {
            var z: V = undefined;
            for (x, y, &z) |a, b, *c| c.* = a - b;
            return z;
        }
        pub fn scale(x: V, t: f64) V {
            var z: V = undefined;
            for (x, &z) |a, *c| c.* = a * t;
            return z;
        }
        pub fn norm(x: V) f64 {
            var s: f64 = 0;
            for (x) |v| s = math.hypot(s, v);
            return s;
        }
        pub fn dist(x: V, y: V) f64 {
            return norm(sub(x, y));
        }
        pub fn segment(x: V, y: V, t: f64) !V {
            if (!(t >= 0 and t <= 1)) return error.InvalidParameter;
            return add(scale(x, 1 - t), scale(y, t));
        }
        pub fn diameter(xs: []const V) !f64 {
            try validate(xs);
            var d: f64 = 0;
            for (xs, 0..) |x, i| for (xs[0..i]) |y| {
                d = @max(d, dist(x, y));
            };
            return finite(d);
        }
        pub fn triangle(a: V, b: V, c: V) f64 {
            return dist(a, b) / 2 + dist(b, c) / 2 + dist(c, a) / 2;
        }
        pub fn support(xs: []const V, g: V) !usize {
            if (xs.len == 0) return error.EmptySet;
            var best: usize = 0;
            var m = try finite(dot(xs[0], g));
            for (xs[1..], 1..) |x, i| {
                const v = try finite(dot(x, g));
                if (v > m) {
                    best = i;
                    m = v;
                }
            }
            return best;
        }
        /// Equation (3.1), with dimensions q_i and repeated sites allowed.
        pub fn transport(from: []const V, to: []const V, dims: []const usize) !f64 {
            if (from.len != to.len or from.len != dims.len) return error.InvalidShape;
            var s: f64 = 0;
            for (from, to, dims) |x, y, d| {
                if (d == 0) return error.InvalidDimension;
                s += dist(x, y) * @log2(@as(f64, @floatFromInt(d)));
            }
            return finite(s);
        }
        pub fn lipschitz(xs: []const V, ys: []const V, factor: f64, tol: f64) !bool {
            if (xs.len != ys.len) return error.InvalidShape;
            if (try finite(factor) < 0 or try finite(tol) < 0) return error.InvalidParameter;
            try validate(xs);
            try validate(ys);
            for (xs, ys, 0..) |x, y, i| for (xs[0..i], ys[0..i]) |u, v| {
                if (try finite(dist(y, v)) > try finite(factor * dist(x, u) + tol)) return false;
            };
            return true;
        }
        /// Nearest point in the closed axis-aligned box.
        pub fn clamp(x: V, low: V, high: V) !V {
            var y: V = undefined;
            for (x, low, high, &y) |t, a, b, *v| {
                if (!(a <= b)) return error.InvalidParameter;
                v.* = math.clamp(try finite(t), a, b);
            }
            return y;
        }
    };
}

// A binary64 product is an integer multiple of 2^-2148 and has magnitude
// below 2^2048. Six such products fit in 66 limbs. Use the exact sign on
// ambiguous turns, including exact collinearity and subnormal coordinates.
const Accumulator = struct {
    limbs: [66]u64 = @splat(0),
    const Parts = struct {
        m: u64,
        shift: u12,
        negative: bool,
        fn split(x: f64) Parts {
            const bits: u64 = @bitCast(x);
            const e: u11 = @truncate(bits >> 52);
            const m = bits & ((1 << 52) - 1);
            return .{ .m = if (e == 0) m else m | (1 << 52), .shift = if (e == 0) 0 else e - 1, .negative = bits >> 63 != 0 };
        }
    };
    fn addWord(self: *Accumulator, index: usize, word: u64) void {
        var i = index;
        var w = word;
        while (w != 0) : (i += 1) {
            const t = @addWithOverflow(self.limbs[i], w);
            self.limbs[i] = t[0];
            w = t[1];
        }
    }
    fn product(pos: *Accumulator, neg: *Accumulator, x: f64, y: f64, minus: bool) void {
        const a = Parts.split(x);
        const b = Parts.split(y);
        const p = @as(u128, a.m) * b.m;
        const s = a.shift + b.shift;
        const i = s / 64;
        const b0: u6 = @truncate(s);
        const target = if ((a.negative != b.negative) != minus) neg else pos;
        const low: u64 = @truncate(p);
        const high: u64 = @truncate(p >> 64);
        target.addWord(i, low << b0);
        target.addWord(i + 1, high << b0);
        if (b0 != 0) {
            const b1: u6 = 0 -% b0;
            target.addWord(i + 1, low >> b1);
            target.addWord(i + 2, high >> b1);
        }
    }
};

/// Sign of the orientation determinant for three finite points.
pub fn orientation(a: Point, b: Point, c: Point) math.Order {
    const l = (b[0] - a[0]) * (c[1] - a[1]);
    const r = (b[1] - a[1]) * (c[0] - a[0]);
    const err = 8 * math.floatEps(f64) * (@abs(l) + @abs(r));
    if (math.isFinite(err) and err >= math.floatMin(f64) and @abs(l - r) > err)
        return math.order(l, r);
    var pos: Accumulator = .{};
    var neg: Accumulator = .{};
    const xs = [_]Point{ a, b, c };
    for (xs, 0..) |x, i| {
        Accumulator.product(&pos, &neg, x[0], xs[(i + 1) % 3][1], false);
        Accumulator.product(&pos, &neg, x[1], xs[(i + 1) % 3][0], true);
    }
    var i = pos.limbs.len;
    while (i != 0) {
        i -= 1;
        if (pos.limbs[i] != neg.limbs[i]) return math.order(pos.limbs[i], neg.limbs[i]);
    }
    return .eq;
}

fn lessPoint(xs: []const Point, i: usize, j: usize) bool {
    const x = xs[i];
    const y = xs[j];
    if (x[0] != y[0]) return x[0] < y[0];
    if (x[1] != y[1]) return x[1] < y[1];
    return i < j;
}

/// Counterclockwise extreme vertices, without a repeated endpoint. The caller
/// owns the returned index slice. The first copy of a repeated point wins.
pub fn hull(a: Allocator, xs: []const Point) ![]usize {
    try Plane.validate(xs);
    const order = try a.alloc(usize, xs.len);
    defer a.free(order);
    for (order, 0..) |*v, i| v.* = i;
    std.mem.sort(usize, order, xs, lessPoint);
    var n: usize = 0;
    for (order) |i| {
        if (n != 0 and std.mem.eql(f64, &xs[order[n - 1]], &xs[i])) continue;
        order[n] = i;
        n += 1;
    }
    if (n <= 2) return a.dupe(usize, order[0..n]);
    const stack = try a.alloc(usize, try math.mul(usize, n, 2));
    defer a.free(stack);
    var k: usize = 0;
    for (0..2) |direction| {
        const start = k;
        for (0..n) |t| {
            const i = order[if (direction == 0) t else n - 1 - t];
            while (k >= start + 2 and orientation(xs[stack[k - 2]], xs[stack[k - 1]], xs[i]) != .gt) k -= 1;
            stack[k] = i;
            k += 1;
        }
        k -= 1;
    }
    return a.dupe(usize, stack[0..k]);
}

/// Δ(S) = half the perimeter, with a segment counted in both directions.
/// Empty sets follow the zero convention in OpenAI's TensorRate.W.
pub fn delta(a: Allocator, xs: []const Point) !f64 {
    const vertices = try hull(a, xs);
    defer a.free(vertices);
    if (vertices.len < 2) return 0;
    if (vertices.len == 2) return finite(Plane.dist(xs[vertices[0]], xs[vertices[1]]));
    var sum: f64 = 0;
    var corr: f64 = 0;
    var last = xs[vertices[vertices.len - 1]];
    for (vertices) |i| {
        const term = Plane.dist(last, xs[i]) / 2 - corr;
        const t = sum + term;
        corr = (t - sum) - term;
        sum = t;
        last = xs[i];
    }
    return finite(sum);
}

pub const Median = struct {
    point: Point,
    /// The objective at point is an upper bound even if iterations ran out.
    cost: f64,
    /// Subgradient lower estimate in real arithmetic, subject to roundoff.
    lower: f64,
    iterations: usize,
};

/// Weighted Fermat-Weber problem in Theorem 8.1. Modified Weiszfeld step
/// handles a current estimate coinciding with one or more data points.
pub fn geometricMedian(xs: []const Point, weights: []const f64, rel: f64, limit: usize) !Median {
    if (xs.len == 0 or xs.len != weights.len) return error.InvalidShape;
    if (try finite(rel) < 0) return error.InvalidTolerance;
    try Plane.validate(xs);
    var center = Plane.origin;
    var sum: f64 = 0;
    for (xs, weights) |x, w| {
        if (try finite(w) < 0) return error.InvalidWeight;
        if (w == 0) continue;
        sum = try finite(sum + w);
        center = try Plane.segment(center, x, w / sum);
    }
    if (sum == 0) return .{ .point = xs[0], .cost = 0, .lower = 0, .iterations = 0 };
    var it: usize = 0;
    while (true) : (it += 1) {
        var coincident: f64 = 0;
        var vector = Plane.origin;
        var denominator: f64 = 0;
        var cost: f64 = 0;
        var radius: f64 = 0;
        for (xs, weights) |x, w| {
            if (w == 0) continue;
            const dist = try finite(Plane.dist(center, x));
            if (dist == 0) {
                coincident += w;
                continue;
            }
            radius = @max(radius, dist);
            cost = try finite(cost + w * dist);
            const coeff = try finite(w / dist);
            vector = Plane.add(vector, Plane.scale(Plane.sub(x, center), coeff));
            denominator = try finite(denominator + coeff);
        }
        const n = try finite(Plane.norm(vector));
        const residual = @max(0, n - coincident);
        const gap = try finite(radius * residual);
        if (it == limit or gap <= rel * cost or residual == 0)
            return .{ .point = center, .cost = cost, .lower = @max(0, cost - gap), .iterations = it };
        const next = Plane.add(center, Plane.scale(vector, (residual / n) / denominator));
        if (std.mem.eql(f64, &center, &next))
            return .{ .point = center, .cost = cost, .lower = @max(0, cost - gap), .iterations = it };
        center = next;
    }
}

test "maximal directed sides for a point, segment, polygon and repeated vertices" {
    const a = std.testing.allocator;
    const xs = [_]Point{ .{ 2, 1 }, .{ 0, 0 }, .{ 2, 0 }, .{ 0, 1 }, .{ 1, 0 }, .{ 1, 0.5 }, .{ 0, 0 } };
    const ids = try hull(a, &xs);
    defer a.free(ids);
    try std.testing.expectEqualSlices(usize, &.{ 1, 2, 0, 3 }, ids);
    try std.testing.expectEqual(3.0, try delta(a, &xs));
    try std.testing.expectEqual(0.0, try delta(a, &.{}));
    try std.testing.expectEqual(0.0, try delta(a, &.{ .{ 2, 2 }, .{ 2, 2 } }));
    try std.testing.expectEqual(5.0, try delta(a, &.{ .{ 0, 0 }, .{ 1.5, 2 }, .{ 3, 4 } }));
    try std.testing.expectError(error.NonFinite, delta(a, &.{.{ math.nan(f64), 0 }}));
}
test "orientation includes subnormals, extreme coordinates and close cancellation" {
    const eps = math.floatTrueMin(f64);
    const large = math.floatMax(f64);
    try std.testing.expectEqual(math.Order.gt, orientation(.{ 0, 0 }, .{ eps, 0 }, .{ 0, eps }));
    try std.testing.expectEqual(math.Order.lt, orientation(.{ large, large }, .{ large, -large }, .{ 0, 0 }));
    try std.testing.expectEqual(math.Order.gt, orientation(.{ 0, 0 }, .{ 1, 1 }, .{ 1, 1 + math.floatEps(f64) }));
    try std.testing.expectEqual(math.Order.eq, orientation(.{ -large, -large }, .{ eps, eps }, .{ large, large }));
}
test "transport, interpolation, repeated points and geometric median" {
    const xs = &[_]Point{ .{ 0, 0 }, .{ 1, 0 }, .{ 0.5, @sqrt(3.0) / 2.0 } };
    const m = try geometricMedian(xs, &.{ 1, 1, 1 }, 1e-12, 80);
    try std.testing.expectApproxEqAbs(@as(f64, @sqrt(3.0)), m.cost, 1e-14);
    const med = try geometricMedian(&.{ .{ -1, 0 }, .{ 0, 0 }, .{ 2, 0 } }, &.{ 2, 4, 1 }, 1e-12, 100);
    try std.testing.expectEqual(4.0, med.cost);
    const p = try Plane.segment(xs[0], xs[1], 0.5);
    try std.testing.expectEqual(0.5, try Plane.transport(&.{p}, xs[1..2], &.{2}));
    try std.testing.expect(try Plane.lipschitz(xs, &.{ p, p, p }, 1, 0));
    try std.testing.expectEqual(1.0, try Plane.diameter(xs));
    try std.testing.expectEqual(1.5, Plane.triangle(xs[0], xs[1], xs[2]));
    try std.testing.expectEqual(2, try Plane.support(xs, .{ 0, 1 }));
}
