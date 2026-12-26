//! Appendix B. Logistic projections and the normal scale mixture.
//! Bounds below assume real arithmetic and independent ideal samples.
const std = @import("std");
const math = std.math;
const finite = @import("algebra.zig").Ops(f64).check;

fn asFloat(n: usize) f64 {
    return @floatFromInt(n);
}

/// Pr[Z·v > t] for a unit vector v. The exponential argument is nonpositive.
pub fn tail(t: f64) !f64 {
    const x = @exp(-@abs(try finite(t)));
    return if (t > 0) x / (1 + x) else 1 / (1 + x);
}

/// Density of the same one-dimensional projection.
pub fn density(t: f64) !f64 {
    const x = @exp(-@abs(try finite(t)));
    return x / ((1 + x) * (1 + x));
}

/// E[max(0, t + a Z·v)] for a ≥ 0.
pub fn stopLoss(a: f64, t: f64) !f64 {
    if (try finite(a) < 0) return error.InvalidParameter;
    _ = try finite(t);
    const base = @max(t, 0);
    if (a == 0) return base;
    return finite(base + a * math.log1p(@exp(-@abs(t) / a)));
}

/// E[max(s, t + a Z·v)]. Avoid overflow in the score difference.
pub fn pair(a: f64, s: f64, t: f64) !f64 {
    if (try finite(a) < 0) return error.InvalidParameter;
    _ = try finite(s);
    _ = try finite(t);
    if (a == 0) return @max(s, t);
    const gap = if (math.isFinite(s - t)) @abs(s - t) / a else @abs(s / a - t / a);
    return finite(@max(s, t) + a * math.log1p(@exp(-gap)));
}

/// πu/sinh(πu). The limit at zero is one.
pub fn characteristic(u: f64) !f64 {
    const a = math.pi * @abs(try finite(u));
    if (a == 0) return 1;
    if (a > 760) return 0;
    if (a < 1) return a / math.sinh(a);
    return @exp(@log(2 * a) - a) / -math.expm1(-2 * a);
}

/// Series correction π²/6 − Σ 1/j² rounded to f64. Summing
/// backward with a wider accumulator protects the small residual.
pub fn omittedMean(terms: usize) !f64 {
    if (terms == 0) return error.InvalidParameter;
    var sum: f128 = 0;
    var i = terms;
    while (i > 0) : (i -= 1) {
        const j: f128 = @floatFromInt(i);
        sum += 1 / (j * j);
    }
    return @floatCast(@max(@as(f128, math.pi * math.pi / 6.0) - sum, 0));
}

/// Input is a realized sequence of independent unit exponentials ξ₁…ξₘ.
/// Multiply one standard Gaussian vector by this factor for all columns.
pub fn correctedScale(noise: []const f64) !f64 {
    var s = try omittedMean(noise.len);
    for (noise, 1..) |x, i| {
        if (try finite(x) < 0) return error.InvalidParameter;
        const j = asFloat(i);
        s = try finite(s + x / (j * j));
    }
    return finite(@sqrt(2.0) * @sqrt(s));
}

/// Reusable coefficients of the truncated Gaussian scale mixture.
pub const Noise = struct {
    allocator: std.mem.Allocator,
    factors: []const f64,
    tail_mean: f64,

    pub fn init(a: std.mem.Allocator, terms: usize) !Noise {
        if (terms == 0) return error.InvalidParameter;
        const factors = try a.alloc(f64, terms);
        errdefer a.free(factors);
        for (factors, 1..) |*f, i| {
            const j = asFloat(i);
            f.* = 1 / (j * j);
        }
        return .{ .allocator = a, .factors = factors, .tail_mean = try omittedMean(terms) };
    }

    pub fn deinit(self: *Noise) void {
        self.allocator.free(self.factors);
        self.* = undefined;
    }

    pub fn draw(self: Noise, comptime d: usize, rng: std.Random) ![d]f64 {
        var scale = self.tail_mean;
        for (self.factors) |s| scale += s * rng.floatExp(f64);
        const sd = try finite(@sqrt(2 * scale));
        var z: [d]f64 = undefined;
        for (&z) |*u| u.* = try finite(sd * rng.floatNorm(f64));
        return z;
    }
};

/// Radius in space around the chosen centering point. Scores may differ.
pub const ErrorBounds = struct {
    bias: f64,
    trial_stddev: f64,

    pub fn init(rank: usize, dimension: usize, radius: f64, terms: usize) !ErrorBounds {
        if (terms == 0 or try finite(radius) < 0) return error.InvalidParameter;
        if (rank == 0 or dimension == 0 or radius == 0) return .{ .bias = 0, .trial_stddev = 0 };
        const m = asFloat(terms);
        const d = asFloat(dimension);
        const scale = try finite(asFloat(rank) * radius);
        return .{
            .bias = try finite(scale * @sqrt(math.pi * d / (6 * m * m * m))),
            .trial_stddev = try finite(scale * (math.pi * @sqrt(d / 3))),
        };
    }

    /// Chebyshev radius around the sample average with failure probability
    /// at most alpha. Each independent trial is a pair of opposite draws.
    pub fn confidenceRadius(self: ErrorBounds, pairs: usize, alpha: f64) !f64 {
        if (pairs == 0 or !(alpha > 0 and alpha < 1)) return error.InvalidParameter;
        if (try finite(self.trial_stddev) < 0 or try finite(self.bias) < 0) return error.InvalidParameter;
        return finite(self.bias + self.trial_stddev / (@sqrt(asFloat(pairs)) * @sqrt(alpha)));
    }
};

test "B.5 stable tails, stop losses and Fourier transform" {
    const t = std.testing;
    try t.expectEqual(0.5, try tail(0));
    try t.expectEqual(0.25, try density(0));
    try t.expectEqual(1.0, try tail(-1024));
    try t.expectEqual(0.0, try tail(1024));
    try t.expectEqual(0.0, try density(-1024));
    try t.expectEqual(1.0, try characteristic(0));
    try t.expectEqual(0.0, try characteristic(math.floatMax(f64)));
    try t.expectEqual(@as(f64, math.ln2), try stopLoss(1, 0));
    try t.expectEqual(3.0, try stopLoss(0, 3));
    try t.expectEqual(2.0, try pair(0, 2, -1));
    try t.expectEqual(1.0, try pair(1, 1, -1024));
    try t.expectApproxEqRel(@as(f64, 1.1269280110429725e308), try pair(1e308, 1e308, -1e308), 1e-14);
    for ([_]f64{ 0.001, 0.2, 1, 16, 128 }) |u| {
        try t.expectApproxEqAbs(@as(f64, 1), try tail(u) + try tail(-u), 1e-15);
        try t.expectApproxEqRel(math.pi * u / math.sinh(math.pi * u), try characteristic(-u), 1e-12);
    }
    try t.expectError(error.NonFinite, tail(math.nan(f64)));
    try t.expectError(error.InvalidParameter, stopLoss(-1, 1));
}

test "B.1 mean correction, deterministic draw and finite sample bounds" {
    const t = std.testing;
    try t.expectApproxEqAbs(@as(f64, math.pi * math.pi / 6.0 - 1), try omittedMean(1), 1e-15);
    try t.expectApproxEqAbs(@as(f64, math.pi / @sqrt(3.0)), try correctedScale(&.{ 1, 1, 1 }), 1e-15);
    const short = try ErrorBounds.init(2, 4, 1.5, 10);
    const long = try ErrorBounds.init(2, 4, 1.5, 40);
    try t.expectEqual(short.bias / 8, long.bias);
    try t.expectApproxEqAbs(2 * (try short.confidenceRadius(16, 0.1) - short.bias), try short.confidenceRadius(4, 0.1) - short.bias, 1e-14);
    try t.expectEqual(0.0, try (try ErrorBounds.init(2, 0, 0, 1)).confidenceRadius(2, 0.1));
    try t.expectError(error.InvalidParameter, omittedMean(0));
    try t.expectError(error.InvalidParameter, correctedScale(&.{ 1, -1 }));
    try t.expectError(error.InvalidParameter, short.confidenceRadius(1, 0));
    try t.expectError(error.InvalidParameter, short.confidenceRadius(1, math.nan(f64)));
}
