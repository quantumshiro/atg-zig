//! Spectral inequalities on finite data. H and P are log-values, with -∞ for
//! zero. A lower or upper bound is not an evaluation of P on arbitrary tensors.
const std = @import("std");
const math = std.math;
const alg = @import("algebra.zig");
const finite = alg.Ops(f64).check;
const Tensor = @import("tensor.zig").Tensor;
const Target = @import("shared.zig").Target;
const Prices = @import("shared.zig").Prices;
const Allocator = std.mem.Allocator;
const inf = math.inf(f64);
pub const zero_value = -inf;

fn scalar(n: anytype) f64 {
    return @floatFromInt(n);
}
fn nonneg(x: f64) !void {
    if (try finite(x) < 0) return error.InvalidParameter;
}
fn value(x: f64) !void {
    if (x != zero_value) try nonneg(x);
}

/// Entropy in bits, with 0 log 0 = 0. Input must already be normalized.
pub fn entropy(probs: []const f64) !f64 {
    var h: f64 = 0;
    var s: f64 = 0;
    var c: f64 = 0;
    for (probs) |p| {
        if (!(p >= 0 and p <= 1)) return error.InvalidProbability;
        const y = p - c;
        const t = s + y;
        c = (t - s) - y;
        s = t;
        if (p > 0) h -= p * @log2(p);
    }
    if (@abs(1 - s) > 1e-12) return error.InvalidProbability;
    return h;
}

/// Scaled spectral functional applied to a cut of a flattening (§3).
pub fn cutValue(rank: usize, scale: f64) !f64 {
    try nonneg(scale);
    if (rank == 0) return zero_value;
    return finite(scale * @log2(scalar(rank)));
}

/// Exact direct-sum rule for one fixed H on S. Also an upper bound for
/// ordinary sums, or when the inputs are only upper bounds on H.
pub fn directSum(width: f64, values: []const f64) !f64 {
    try nonneg(width);
    var m: f64 = zero_value;
    for (values) |x| {
        try value(x);
        m = @max(x, m);
    }
    if (m == zero_value) return m;
    if (width == 0) {
        if (m != 0) return error.InvalidScale;
        return 0;
    }
    var sum: f64 = 0;
    for (values) |x| sum += @exp2((x - m) / width);
    return finite(m + width * @log2(sum));
}
/// Equation (3.2), using only the number of summands and a common cap.
pub fn sumUpper(width: f64, maximum: f64, terms: usize) !f64 {
    try nonneg(width);
    try value(maximum);
    if (terms == 0 or maximum == zero_value) return zero_value;
    return finite(maximum + width * @log2(scalar(terms)));
}
/// Invert (3.2) for a wire decomposition of Z (Corollary 1.2).
pub fn largestWireLower(lower: f64, width: f64, terms: usize) !f64 {
    if (terms == 0) return error.EmptySet;
    try nonneg(width);
    _ = try finite(lower);
    return @max(0, lower - width * @log2(scalar(terms)));
}
/// Equations (4.1) and (4.2).
pub fn copyUpper(price: f64, old_width: f64, new_width: f64, count: usize) !f64 {
    try nonneg(price);
    try nonneg(old_width);
    if (try finite(new_width) < old_width or count == 0) return error.InvalidParameter;
    return finite(price + (new_width - old_width) * @log2(scalar(count)));
}
pub fn blocksLower(width: f64, probs: []const f64, prices: []const f64) !f64 {
    if (probs.len != prices.len) return error.InvalidShape;
    try nonneg(width);
    var lower = width * try entropy(probs);
    for (probs, prices) |p, x| {
        try value(x);
        if (p == 0) continue;
        if (x == zero_value) return error.ZeroBlock;
        lower += p * x;
    }
    return finite(lower);
}
/// Theorem 2.1, including the always valid lower bound 1 for ε < 1.
/// Returns a real bound and deliberately does not round up a floating result.
pub fn rankLower(r: usize, epsilon: f64, b: u32, q: u32) !f64 {
    if (r == 0 or !(epsilon >= 0 and epsilon < 1) or q == 0) return error.InvalidParameter;
    const t = (1 - epsilon) * (1 + epsilon);
    const loss = math.log1p(epsilon / @sqrt(t)) / math.ln2;
    return @max(1, t * scalar(r) * ((scalar(q) - loss) / (scalar(b) + scalar(q))));
}
/// Denominator penalty Δ(S) log₂(2+h_m) from (6.1), before the o(m) term.
pub fn heightPenalty(width: f64, h: u64) !f64 {
    try nonneg(width);
    return finite(width * @log2(2 + scalar(h)));
}

/// The parameters of Theorem 8.1. A missing divisible error permits β = 0
/// even if the other terms are not integral.
pub const Budget = struct {
    alpha: f64,
    beta: f64,
    theta: f64,

    pub fn init(epsilon: f64, b: u32, q: u32) !Budget {
        return initWide(epsilon, b, q);
    }
    pub fn initWide(epsilon: f64, b: u64, q: u64) !Budget {
        if (q == 0 or !(epsilon >= 0 and epsilon < 1.0 / 3.0)) return error.InapplicableBound;
        const alpha = math.log1p(3 * epsilon) / math.ln2;
        const den = scalar(q) + scalar(b);
        const beta = scalar(b) / den;
        const theta = scalar(q) / den - alpha;
        if (!(theta > 0)) return error.InapplicableBound;
        return .{ .alpha = alpha, .beta = beta, .theta = theta };
    }
    /// Sharper form with supplied upper bounds on the two excess prices.
    pub fn lower(b: Budget, w: f64, width: f64, low_excess: f64, high_excess: f64) !f64 {
        try nonneg(w);
        try nonneg(width);
        try nonneg(low_excess);
        try nonneg(high_excess);
        const h = try entropy(&.{ b.theta, b.alpha, b.beta });
        const loss = b.alpha * low_excess + b.beta * high_excess + width * h;
        return @max(0, try finite(w - loss / b.theta));
    }
    /// Theorem 8.1, evaluating the common geometric upper bound at a candidate center.
    pub fn geometric(b: Budget, p: Prices) !f64 {
        return b.lower(p.weight, p.width, p.chiUpper(), p.chiUpper());
    }
    /// Coarser bound (1.1) = (8.1).
    pub fn traceBound(b: Budget, p: Prices) !f64 {
        const loss = (b.alpha + b.beta) * p.diameter * p.log_entries + p.width * @log2(@as(f64, 3));
        return @max(0, try finite(p.weight - loss / b.theta));
    }
};

/// Corollary 1.2. All prices and losses are normalized by the number of
/// copies. The logarithm of the number of summands can be supplied directly.
pub const PerCopy = struct {
    target: f64,
    price: f64,
    largest_wire: f64,
    trace_loss: f64,
    selector_loss: f64,
    geometric_price: f64,
    geometric_wire: f64,
    rates: Budget,

    pub fn compute(p: Prices, n: u64, epsilon: f64, b: u64, q: u64, log_terms: f64) !PerCopy {
        if (n == 0) return error.InvalidParameter;
        try nonneg(log_terms);
        try validatePrices(p);
        const rates = try Budget.initWide(epsilon, b, q);
        const copies = scalar(n);
        const charge = try finite((rates.alpha + rates.beta) * p.diameter * p.log_entries);
        const overhead = try finite(p.width * (@log2(@as(f64, 3)) / copies));
        const loss = try finite((charge + overhead) / rates.theta);
        const selectors = try finite(p.width * (log_terms / copies));
        const price = @max(0, p.weight - loss);
        // In the sharper form χ grows linearly with n. Only the entropy
        // penalty is independent of n before normalization.
        const geo = try rates.lower(p.weight, p.width / copies, p.chiUpper(), p.chiUpper());
        return .{ .target = p.weight, .price = price, .largest_wire = @max(0, price - selectors), .trace_loss = loss, .selector_loss = selectors, .geometric_price = geo, .geometric_wire = @max(0, geo - selectors), .rates = rates };
    }

    fn validatePrices(p: Prices) !void {
        for ([_]f64{ p.weight, p.diameter, p.log_entries, p.width, p.star.cost }) |v| try nonneg(v);
    }

    /// Each of ε, b/q, log₂(terms)/n and 1/n must be at most this δ
    /// to ensure a per-copy loss ≤ gap, assuming the stability inequality.
    /// The stated coefficient is proved in PerCopy.modulus over the reals.
    pub fn tolerance(p: Prices, gap: f64) !f64 {
        try validatePrices(p);
        try nonneg(gap);
        if (gap == 0) return error.InvalidParameter;
        const slope = try finite(14 * p.diameter * p.log_entries + 5 * p.width);
        if (slope == 0) return 1.0 / 16.0;
        const delta = @min(1.0 / 16.0, gap / slope);
        if (delta == 0) return error.Underflow;
        return delta;
    }
};

test "Corollary 1.2 without materializing a tensor power or selector" {
    const t = std.testing;
    const target = Target{ .sites = 3, .labels = &.{.{ .sites = &.{ 0, 1, 2 }, .dim = 2 }} };
    const p = try target.prices(t.allocator, &.{ .{ 0, 0 }, .{ 1, 0 }, .{ 0.5, @sqrt(@as(f64, 3)) / 2 } });
    const n: u64 = 1_000_000_000_000;
    const result = try PerCopy.compute(p, n, 1.0e-8, 1, 100_000_000, 100000);
    try t.expectApproxEqAbs(1.5, result.target, 1e-14);
    try t.expect(result.largest_wire > 1.49999 and result.largest_wire < 1.5);
    try t.expect(result.geometric_wire >= result.largest_wire);
    const delta = try PerCopy.tolerance(p, 0.001);
    const edge = try PerCopy.compute(p, n, delta, 0, 1, delta * scalar(n));
    try t.expect(edge.largest_wire >= 1.499);
    const exact = try PerCopy.compute(p, n, 0, 0, math.maxInt(u64), 0);
    try t.expectEqual(p.weight, exact.geometric_wire);
    const single = try PerCopy.compute(p, 1, 0.001, 1, 200, 3);
    try t.expectApproxEqAbs(try single.rates.traceBound(p), single.price, 1e-14);
    try t.expectError(error.InvalidParameter, PerCopy.compute(p, 0, 0, 0, 1, 0));
    try t.expectError(error.InapplicableBound, PerCopy.compute(p, 1, 0.1, math.maxInt(u64), 1, 0));
    try t.expectError(error.InvalidParameter, PerCopy.tolerance(p, 0));
}

pub const Precision = struct {
    radix: u32 = 2,
    b: u32,
    q: u32,
    pub fn validate(p: Precision) !void {
        if (p.radix < 2 or p.radix % 2 != 0 or p.q == 0) return error.InvalidPrecision;
    }
    pub fn multiple(p: Precision, x: anytype, e: i64) !bool {
        try p.validate();
        if (@TypeOf(x) == alg.Dyadic) {
            if (p.radix != 2) return error.UnsupportedRadix;
            return x.multiple(e);
        }
        if (@TypeOf(x) == alg.Rational) return x.multiple(p.radix, e);
        if (@typeInfo(@TypeOf(x)) == .int and @bitSizeOf(@TypeOf(x)) <= 128)
            return alg.Rational.int(math.cast(i128, x) orelse return error.Overflow).multiple(p.radix, e);
        @compileError("Divisibility needs an exact integer, Rational or Dyadic");
    }
};

pub const Audit = struct {
    epsilon: f64,
    low_max: f64,
    high_is_zero: bool,
    precision: Precision,

    pub fn budget(self: Audit) !Budget {
        return Budget.init(self.epsilon, if (self.high_is_zero) 0 else self.precision.b, self.precision.q);
    }
    pub fn rankBound(self: Audit, rank: usize) !f64 {
        if (self.precision.radix != 2) return error.UnsupportedRadix;
        return rankLower(rank, self.epsilon, self.precision.b, self.precision.q);
    }
};

/// Check the hypotheses using exact entry arithmetic. The caller passes
/// Y, Z and G. This computes L = Y - (Z + G), then measures it numerically.
/// No upper bound on |G| is imposed and no norm of G is evaluated.
pub fn audit(comptime K: type, a: Allocator, t: Target, z: Tensor(K), g: Tensor(K), p: Precision) !Audit {
    try p.validate();
    if (!z.sameShape(g)) return error.InvalidShape;
    const dims = try t.dimensions(a);
    defer a.free(dims);
    if (!std.mem.eql(usize, dims, z.dims)) return error.InvalidShape;
    var low = try t.dense(K, a);
    defer low.deinit();
    const R = alg.Ops(K);
    for (low.data, z.data, g.data) |*y, zv, gv| {
        if (!try p.multiple(zv, -@as(i64, p.b))) return error.DenominatorExceeded;
        if (!try p.multiple(gv, p.q)) return error.NotDivisible;
        y.* = try R.sub(y.*, try R.add(zv, gv));
        if (!R.eql(y.*, R.zero) and R.abs(y.*) == 0) return error.NormUnderflow;
    }
    return .{
        .epsilon = try low.norm() / @sqrt(scalar(try t.supportSize())),
        .low_max = try low.maxAbs(),
        .high_is_zero = g.supportSize() == 0,
        .precision = p,
    };
}

/// Theorem 8.3. A log scale avoids squaring tiny cosines.
pub fn correlationLower(weight: f64, width: f64, gamma: f64) !f64 {
    try nonneg(weight);
    try nonneg(width);
    if (!(gamma > 0 and gamma <= 1)) return error.InvalidCosine;
    return @max(0, try finite(weight + 2 * width * @log2(gamma)));
}

/// Absolute Hermitian Frobenius cosine, scaled before taking products.
pub fn cosine(comptime K: type, x: Tensor(K), y: Tensor(K)) !f64 {
    if (!x.sameShape(y)) return error.InvalidShape;
    const nx = try x.norm();
    const ny = try y.norm();
    if (nx == 0 or ny == 0) return error.ZeroTensor;
    var s = alg.Complex.init(0, 0);
    var compensation = alg.Complex.init(0, 0);
    for (x.data, y.data) |a, b| {
        const u = asComplex(a);
        const v = asComplex(b);
        const term = alg.Complex.init(u.re / nx, -u.im / nx).mul(.init(v.re / ny, v.im / ny));
        const corrected = term.sub(compensation);
        const next = s.add(corrected);
        compensation = next.sub(s).sub(corrected);
        s = next;
    }
    return @min(1, try finite(math.hypot(s.re, s.im)));
}
fn asComplex(x: anytype) alg.Complex {
    if (@TypeOf(x) == alg.Complex) return x;
    if (@TypeOf(x) == f64) return .init(x, 0);
    if (@typeInfo(@TypeOf(x)) == .int) return .init(@floatFromInt(x), 0);
    return .init(x.toFloat(), 0);
}

/// Logarithmic form of Corollary 8.5. Use as a fallback even when
/// a huge denominator leaves no room for the sharp entropy estimate.
pub fn oppositeUniform(edges: u64, b: u64, width: f64) !f64 {
    if (edges == 0) return error.InvalidParameter;
    try nonneg(width);
    const cost = 1 + math.log1p(scalar(b) / scalar(edges)) / math.ln2;
    return @max(0, try finite(2 * scalar(edges) - @max(2, 6 * width) * cost));
}

/// Finite explicit bound from the proof of Corollary 8.5, with χ = 0.
/// Use this function only after checking the stipulated entrywise precision.
pub fn oppositeLower(edges: u32, b: u32, width: f64) !f64 {
    if (edges == 0) return error.InvalidParameter;
    const baseline = try oppositeUniform(edges, b, width);
    const q = 4 * @as(u64, edges);
    const eps = @max(math.floatTrueMin(f64), @exp2(-3.5 * scalar(edges)));
    const budget = Budget.initWide(eps, b, q) catch return baseline;
    return @max(baseline, try budget.lower(2 * scalar(edges), width, 0, 0));
}

test "entropy, copies, direct sums, blocks and special scales" {
    const t = std.testing;
    try t.expectEqual(1.0, try entropy(&.{ 0, 0.5, 0.5 }));
    try t.expectError(error.InvalidProbability, entropy(&.{ 0.1, 0.2 }));
    try t.expectEqual(zero_value, try cutValue(0, 1));
    try t.expectEqual(0.0, try directSum(0, &.{ zero_value, 0, 0 }));
    try t.expectEqual(10002.0, try directSum(2, &.{ 10000, 10000, zero_value }));
    try t.expectEqual(4.5, try sumUpper(1.5, 3, 2));
    try t.expectEqual(3.0, try largestWireLower(4.5, 1.5, 2));
    try t.expectEqual(3.0, try copyUpper(2, 1, 1.5, 4));
    try t.expectEqual(4.0, try blocksLower(1, &.{ 0.5, 0, 0.5 }, &.{ 2, zero_value, 4 }));
    try t.expectEqual(2.0, try heightPenalty(1, 2));
}

test "two-error identity with large cancelling high term" {
    const t = std.testing;
    const a = t.allocator;
    const D = alg.Dyadic;
    const target = Target{ .sites = 2, .labels = &.{.{ .sites = &.{ 0, 1 }, .dim = 2 }} };
    var z = try target.dense(D, a);
    defer z.deinit();
    var g = try Tensor(D).init(a, z.dims);
    defer g.deinit();
    g.data[1] = .pow2(50_000);
    z.data[1] = try g.data[1].neg();
    z.data[0] = try D.init(63, -6);
    const result = try audit(D, a, target, z, g, .{ .b = 6, .q = 64 });
    try t.expectEqual(1.0 / 64.0, result.low_max);
    try t.expectApproxEqAbs(@as(f64, 1.0 / 64.0 / @sqrt(2.0)), result.epsilon, 1e-14);
    const budget = try result.budget();
    try t.expect(try result.rankBound(2) <= 2);
    const p = try target.prices(a, &.{ .{ 0, 0 }, .{ 1, 0 } });
    try t.expect(try budget.geometric(p) >= try budget.traceBound(p));
    try t.expectError(error.DenominatorExceeded, audit(D, a, target, z, g, .{ .b = 5, .q = 64 }));
    try t.expectError(error.NotDivisible, audit(D, a, target, z, g, .{ .b = 6, .q = 50_001 }));
    try t.expectError(error.InapplicableBound, Budget.init(0.2, 10, 1));
    try t.expectEqual(2.0, try rankLower(2, 0, 0, 1));
    try t.expectEqual(1.0, try rankLower(100, 0.999, 0, 1));
    try t.expect(try oppositeLower(100, 100, 2) > 198);
}

test "even radices, integral congruence and the cosine sharpness example" {
    const t = std.testing;
    const a = t.allocator;
    const target = Target{ .sites = 3, .labels = &.{.{ .sites = &.{ 0, 1, 2 }, .dim = 4 }} };
    var y = try target.dense(i64, a);
    defer y.deinit();
    var z = try y.clone(a);
    defer z.deinit();
    var g = try Tensor(i64).init(a, y.dims);
    defer g.deinit();
    g.data[1] = 36;
    z.data[1] = -36;
    const result = try audit(i64, a, target, z, g, .{ .radix = 6, .b = 0, .q = 2 });
    try t.expectEqual(3.0, try (try result.budget()).lower(3, 1.5, 100, 100));
    try t.expectError(error.InvalidPrecision, audit(i64, a, target, z, g, .{ .radix = 3, .b = 0, .q = 2 }));
    z.data[1] = 0;
    z.data[0] = 0;
    z.data[21] = 0;
    const gamma = try cosine(i64, y, z);
    try t.expectApproxEqAbs(@as(f64, 1.5), try correlationLower(3, 1.5, gamma), 1e-13);
    try t.expectError(error.InvalidCosine, correlationLower(3, 1.5, 0));
}

test "coordinate wire loss covers all denominators and large numbers of edges" {
    const t = std.testing;
    try t.expectEqual(0, try oppositeLower(1, math.maxInt(u32), 2));
    try t.expect(try oppositeLower(math.maxInt(u32), math.maxInt(u32), 2) > 8e9);
    try t.expect(try oppositeUniform(1_000_000, 1_000_000_000_000, 2) > 1_999_000);
    try t.expectError(error.InvalidParameter, oppositeUniform(0, 0, 1));
}

pub const BlockEstimate = struct {
    allocator: Allocator,
    probabilities: []f64,
    lower: f64,
    pub fn deinit(e: *BlockEstimate) void {
        e.allocator.free(e.probabilities);
        e.* = undefined;
    }
};

/// Optimize the right side of (4.2) over probability vectors on the
/// nonzero blocks. Values are lower bounds for a single spectral price.
/// Zero blocks use zero_value. At zero width any maximizing atom works.
pub fn optimalBlocks(a: Allocator, width: f64, prices: []const f64) !BlockEstimate {
    try nonneg(width);
    var m: f64 = zero_value;
    var index: usize = 0;
    for (prices, 0..) |x, i| {
        try value(x);
        if (x > m) {
            m = x;
            index = i;
        }
    }
    if (m == zero_value) return error.ZeroTensor;
    const p = try a.alloc(f64, prices.len);
    errdefer a.free(p);
    if (width == 0) {
        @memset(p, 0);
        p[index] = 1;
    } else {
        var total: f64 = 0;
        var carry: f64 = 0;
        for (prices, p) |x, *q| {
            q.* = @exp2((x - m) / width);
            const y = q.* - carry;
            const t = total + y;
            carry = (t - total) - y;
            total = t;
        }
        for (p) |*q| q.* /= total;
    }
    // Evaluate the returned distribution, including any underflow to zero.
    return .{ .allocator = a, .probabilities = p, .lower = try blocksLower(width, p, prices) };
}

test "Corollary 4.1 optimizes the block estimate, omitting zero blocks" {
    const t = std.testing;
    const p = [_]f64{ 3000, 3002, zero_value, 3000 };
    var opt = try optimalBlocks(t.allocator, 2, &p);
    defer opt.deinit();
    try t.expectEqualSlices(f64, &.{ 0.25, 0.5, 0, 0.25 }, opt.probabilities);
    try t.expectEqual(3004, opt.lower);
    var singleton = try optimalBlocks(t.allocator, 0, &p);
    defer singleton.deinit();
    try t.expectEqualSlices(f64, &.{ 0, 1, 0, 0 }, singleton.probabilities);
    try t.expectEqual(3002, singleton.lower);
    var tiny = try optimalBlocks(t.allocator, 0.001, &p);
    defer tiny.deinit();
    try t.expectEqual(3002, tiny.lower);
    try t.expectError(error.ZeroTensor, optimalBlocks(t.allocator, 1, &.{zero_value}));
    try t.expectError(error.InvalidParameter, optimalBlocks(t.allocator, -1, &p));
}
