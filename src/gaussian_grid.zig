//! Deterministic bounds on √(2π) E sup ⟨G,x⟩ in any positive dimension.
//! The inequalities hold in real arithmetic. This implementation uses f64
//! for the density, moments and finite weighted sums.
const std = @import("std");
const math = std.math;
const geom = @import("geometry.zig");
const finite = @import("algebra.zig").Ops(f64).check;
const Allocator = std.mem.Allocator;
const scale = @sqrt(2.0 * math.pi);

pub const Options = struct {
    half_intervals: usize = 6,
    clip: f64 = 4,
    max_evaluations: usize = 1_000_000,
};

pub const Bounds = struct {
    lower: f64,
    upper: f64,
    /// Amount added to the interpolated upper sum for the Gaussian tails.
    tail: f64,
    evaluations: usize,
    active_dimensions: usize,
};

const Node = struct { position: f64, weight: f64 };

fn density(x: f64) f64 {
    return @exp(-0.5 * x * x) / scale;
}

/// Φ(x)−1/2 for nonnegative x. Expanding the ratio by the density
/// avoids alternating terms. We only need x ≤ 6.
fn halfMass(x: f64) !f64 {
    var term = x;
    var sum = x;
    for (1..256) |k| {
        term *= x * x / @as(f64, @floatFromInt(2 * k + 1));
        const next = sum + term;
        if (next == sum) return sum * density(x);
        sum = next;
    }
    return error.NumericalResolution;
}

fn size(limit: usize, count: usize, d: usize) !usize {
    var prod: usize = 1;
    for (0..d) |_| {
        if (count > limit / prod) return error.OperationBudgetExceeded;
        prod *= count;
    }
    return prod;
}

fn integral(comptime d: usize, oracle: anytype, active: []const usize, nodes: []const Node, count: usize) !f64 {
    var sum: f64 = 0;
    var compensation: f64 = 0;
    for (0..count) |idx| {
        var key = idx;
        var g: [d]f64 = @splat(0);
        var weight: f64 = 1;
        for (active) |j| {
            const node = nodes[key % nodes.len];
            key /= nodes.len;
            g[j] = node.position;
            weight *= node.weight;
        }
        const best = try finite(try oracle.support(g));
        const y = weight * best - compensation;
        const next = sum + y;
        compensation = (next - sum) - y;
        sum = next;
    }
    return finite(scale * sum);
}

/// Conditional means give the lower bound by Jensen. Independent
/// endpoint interpolation gives an upper bound for clipped variables.
/// For one omitted tail the correction is the coordinate range times
/// E[(G-clip)₊]. The grid excludes axes constant on the point set.
pub fn width(comptime d: usize, a: Allocator, points: []const [d]f64, options: Options) !Bounds {
    if (points.len == 0) return error.EmptySet;
    const E = geom.Euclidean(d);
    try E.validate(points);
    var ranges: [d]f64 = undefined;
    for (0..d) |i| {
        var lo = points[0][i];
        var hi = lo;
        for (points[1..]) |p| {
            lo = @min(lo, p[i]);
            hi = @max(hi, p[i]);
        }
        ranges[i] = try finite(hi - lo);
    }
    const Cloud = struct {
        xs: []const [d]f64,

        pub fn support(h: @This(), g: [d]f64) !f64 {
            var best: f64 = 0;
            for (h.xs[1..]) |v| {
                best = @max(best, try finite(E.dot(g, E.sub(v, h.xs[0]))));
            }
            return best;
        }
    };
    return supportBounds(d, a, ranges, Cloud{ .xs = points }, options);
}

/// Integrate an implicit support function with the same quadrature as width().
/// The caller supplies h(g) through oracle.support(g) and the coordinate
/// widths h(e_i) + h(-e_i). Coordinates of zero width have zero mean.
pub fn supportBounds(comptime d: usize, a: Allocator, ranges: [d]f64, oracle: anytype, options: Options) !Bounds {
    const m = options.half_intervals;
    const c = options.clip;
    if (m == 0 or !(c > 0 and c <= 6)) return error.InvalidParameter;
    if (d == 0) return .{ .lower = 0, .upper = 0, .tail = 0, .evaluations = 0, .active_dimensions = 0 };
    var axes: [d]usize = undefined;
    var active: usize = 0;
    var span: f64 = 0;
    for (ranges, 0..) |v, i| {
        if (v == 0) continue;
        if (v < 0) return error.InvalidParameter;
        span = try finite(span + v);
        axes[active] = i;
        active += 1;
    }
    if (active == 0) return .{ .lower = 0, .upper = 0, .tail = 0, .evaluations = 0, .active_dimensions = 0 };
    const count = try math.add(usize, try math.mul(usize, m, 2), 2);
    const nl = try size(options.max_evaluations, count, active);
    const nu = try size(options.max_evaluations - nl, count - 1, active);
    const lower = try a.alloc(Node, count);
    defer a.free(lower);
    const upper = try a.alloc(Node, count - 1);
    defer a.free(upper);
    const step = c / @as(f64, @floatFromInt(m));
    for (upper, 0..) |*node, i| {
        const offset = @as(f64, @floatFromInt(i)) - @as(f64, @floatFromInt(m));
        node.* = .{ .position = offset * step, .weight = 0 };
    }
    var previous: f64 = 0;
    for (0..m) |j| {
        const x = upper[m + j].position;
        const y = upper[m + j + 1].position;
        const next = try halfMass(y);
        const mass = next - previous;
        if (!(mass > 0)) return error.NumericalResolution;
        const mean = (density(x) - density(y)) / mass;
        if (!(mean >= x and mean <= y)) return error.NumericalResolution;
        lower[m + 1 + j] = .{ .position = mean, .weight = mass };
        lower[m - j] = .{ .position = -mean, .weight = mass };
        const right = mass * ((mean - x) / (y - x));
        upper[m + j + 1].weight += right;
        upper[m - j - 1].weight += right;
        upper[m + j].weight += mass - right;
        upper[m - j].weight += mass - right;
        previous = next;
    }
    const tail_prob = 0.5 - previous;
    if (!(tail_prob > 0)) return error.NumericalResolution;
    const clip = upper[2 * m].position;
    const tail_mean = density(clip) / tail_prob;
    if (!(tail_mean >= clip)) return error.NumericalResolution;
    lower[0] = .{ .position = -tail_mean, .weight = tail_prob };
    lower[count - 1] = .{ .position = tail_mean, .weight = tail_prob };
    upper[0].weight += tail_prob;
    upper[count - 2].weight += tail_prob;
    const tail = try finite(scale * span * (density(clip) - clip * tail_prob));
    const lo = try integral(d, oracle, axes[0..active], lower, nl);
    const hi = try finite(try integral(d, oracle, axes[0..active], upper, nu) + tail);
    if (hi + 64 * math.floatEps(f64) * @max(hi, lo) < lo) return error.NumericalResolution;
    return .{ .lower = lo, .upper = @max(lo, hi), .tail = tail, .evaluations = nl + nu, .active_dimensions = active };
}

test "axis-aligned zonotopes, exact tail accounting and constant axes" {
    const t = std.testing;
    const a = t.allocator;
    var box: [16][6]f64 = undefined;
    for (&box, 0..) |*p, i| {
        p.* = @splat(23);
        for (0..4) |j| if (i & (@as(usize, 1) << @intCast(j)) != 0) {
            p[j] += @floatFromInt(j + 1);
        };
    }
    const b = try width(6, a, &box, .{ .half_intervals = 2, .clip = 2 });
    try t.expectApproxEqAbs(10, b.lower, 1e-11);
    try t.expectApproxEqAbs(10, b.upper, 1e-11);
    try t.expectEqual(4, b.active_dimensions);
    try t.expectEqual(6 * 6 * 6 * 6 + 5 * 5 * 5 * 5, b.evaluations);
    try t.expect(b.tail > 0);
    try t.expectError(error.OperationBudgetExceeded, width(6, a, &box, .{ .half_intervals = 2, .max_evaluations = b.evaluations - 1 }));
}
test "deterministic bounds tighten under subdivision for a tilted simplex" {
    const t = std.testing;
    const a = t.allocator;
    const points = [_][3]f64{ .{ 0, 0, 0 }, .{ 1, 1, 0 }, .{ 1, 0, 1 }, .{ 0, 1, 1 } };
    const v = try @import("gaussian.zig").spatialWidth(a, &points);
    const b = try width(3, a, &points, .{ .half_intervals = 4 });
    const fine = try width(3, a, &points, .{ .half_intervals = 8 });
    try t.expect(b.lower < fine.lower and fine.upper < b.upper);
    try t.expect(fine.lower <= v and v <= fine.upper);
    try t.expectError(error.InvalidParameter, width(3, a, &points, .{ .clip = 7 }));
    try t.expectError(error.EmptySet, width(3, a, &.{}, .{}));
}
