//! §6. Finite high-precision examples and the return step of Lemma 6.2.
const std = @import("std");
const math = std.math;
const alg = @import("algebra.zig");
const Q = alg.Rational;
const binomial = @import("combinatorics.zig").binomial;

/// A_ij = D^(m²(i-j)) = u_i v_j. Keep the exponents symbolic so the
/// denominator in the upper right corner need never be materialized.
pub const RankOne = struct {
    radix: u32,
    m: u8,
    order: u64,
    height: u128,

    pub fn init(radix: u32, m: u8) !RankOne {
        if (radix < 2 or radix % 2 != 0 or m == 0 or m >= 64) return error.InvalidParameter;
        const j = @as(u64, 1) << @intCast(m);
        return .{ .radix = radix, .m = m, .order = j, .height = @as(u128, m) * m * (j - 1) };
    }
    pub fn exponent(self: RankOne, i: u64, j: u64) !i128 {
        if (i >= self.order or j >= self.order) return error.InvalidIndex;
        return (@as(i128, i) - j) * self.m * self.m;
    }
    pub fn dyadic(self: RankOne, i: u64, j: u64) !alg.Dyadic {
        if (self.radix < 2 or !math.isPowerOfTwo(self.radix)) return error.NotDyadic;
        const e = try self.exponent(i, j) * @ctz(self.radix);
        return .pow2(math.cast(i32, e) orelse return error.Overflow);
    }
    /// Y=A+P+N where P and N are minus the strictly lower and upper parts.
    pub fn entry(self: RankOne, i: u64, j: u64) !struct { a: Q, p: Q, n: Q } {
        const e = try self.exponent(i, j);
        const v = try alg.Ops(Q).pow(Q.int(self.radix), math.cast(usize, @abs(e)) orelse return error.Overflow);
        const x = if (e < 0) try Q.one.div(v) else v;
        return .{ .a = x, .p = if (e > 0) try x.neg() else Q.zero, .n = if (e < 0) try x.neg() else Q.zero };
    }
    pub fn penalty(self: RankOne, width: f64) !f64 {
        if (!(width >= 0)) return error.InvalidParameter;
        return alg.Ops(f64).check(width * @log2(2 + @as(f64, @floatFromInt(self.height))));
    }
};

pub const Action = enum { retain, absolute, expand };

pub const Expansion = struct {
    n: u32,
    blocks: u32,
    height: u32,
    delta_num: u32,
    delta_den: u32,
    generations: u64,
    threshold: u32,
    high: i128,
    cutoff: i128,

    /// n = block length, b = number of blocks, h clears N and A, M is
    /// the requested integral lattice rate. δ is a positive fraction ≤ 1.
    pub fn init(n: u32, b: u32, h: u32, M: u32, num: u32, den: u32) !Expansion {
        if (n == 0 or b == 0 or M == 0 or num == 0 or num > den) return error.InvalidParameter;
        const divisor = @as(u128, n) * num;
        const numerator = 4 * (divisor + @as(u128, h) * num + @as(u128, n) * den);
        const R: u64 = @intCast((numerator + divisor - 1) / divisor);
        const r: u32 = @intCast((b + R - 1) / R);
        return .{ .n = n, .blocks = b, .height = h, .delta_num = num, .delta_den = den, .generations = R, .threshold = r, .high = @as(i128, M) * n * b, .cutoff = (@as(i128, M) + 2) * n * b };
    }

    /// This test is made before Z = A + N is expanded, while every
    /// remaining factor is still integral.
    pub fn discardInitial(self: Expansion, digit_sum: i128) bool {
        return digit_sum >= self.high;
    }

    pub fn classify(self: Expansion, p: u32, remaining: u32, d: i128) !Action {
        if (@as(u64, p) + remaining > self.blocks) return error.InvalidParameter;
        const limit = @as(u128, self.delta_num) * self.blocks;
        if (@as(u128, p + remaining) * self.delta_den <= limit) return .retain;
        if (d <= self.cutoff) return .absolute;
        // The lemma uses sufficiently accurate starting blocks. A finite
        // instance may violate this hypothesis and then progress can fail.
        if (2 * @as(u128, p) * self.delta_den >= limit or remaining < self.threshold) return error.InsufficientPrecision;
        return .expand;
    }

    /// For N^l = (Z-A)^l. k counts the copies of A in this word.
    pub fn latticeWord(self: Expansion, d: i128, k: u32) bool {
        return k < self.threshold and d >= self.high + @as(i128, self.height) * k;
    }

    /// Upper bound for first-processed-generation labels, the unfinished
    /// flag and a stop index. Does not include coordinate or digit strings.
    pub fn historyBits(self: Expansion) f64 {
        const g: f64 = @floatFromInt(self.generations);
        return @as(f64, @floatFromInt(self.blocks)) * (@log2(2 * g + 3) + 1) + @ceil(@log2(g + 2));
    }
};

/// After removing the k<r terms of (Z-A)^l, substitute Z=A+N in
/// all remaining terms. Combine equal powers at a scalar coordinate.
/// The coefficient of A^(l-j) N^j is a partial alternating binomial sum.
pub fn returnCoefficient(l: usize, r: usize, j: usize) !i128 {
    if (r == 0 or r > l or j > l) return error.InvalidParameter;
    if (l - j < r) return 0;
    const x = try math.mul(i128, try binomial(l, j), try binomial(l - j - 1, r - 1));
    return if (r % 2 == 0) x else -x;
}

/// One coordinate of the exact return expansion. For distinct tensor
/// coordinates, the word masks must be retained instead of grouping.
pub fn splitPower(z: Q, a: Q, l: usize, r: usize) !struct { integral_words: Q, returned: Q } {
    if (r == 0 or r > l or z.den != 1) return error.InvalidParameter;
    const R = alg.Ops(Q);
    const n = try z.sub(a);
    var first = Q.zero;
    for (0..r) |k| {
        const term = try (try R.pow(z, l - k)).mul(try R.pow(try a.neg(), k));
        first = try first.add(try term.mul(Q.int(try binomial(l, k))));
    }
    var second = Q.zero;
    for (0..l - r + 1) |j| {
        const term = try (try R.pow(a, l - j)).mul(try R.pow(n, j));
        second = try second.add(try term.mul(Q.int(try returnCoefficient(l, r, j))));
    }
    return .{ .integral_words = first, .returned = second };
}

test "large height at rank one: identity approximation in radix six and a huge dyadic exponent" {
    const t = std.testing;
    const x = try RankOne.init(6, 2);
    for (0..4) |i| for (0..4) |j| {
        const v = try x.entry(i, j);
        try t.expect((try v.a.add(try v.p.add(v.n))).eql(Q.int(@intFromBool(i == j))));
        try t.expect(v.p.multiple(6, 4) and v.n.multiple(6, -12));
        try t.expect(@abs(v.n.toFloat()) <= 1.0 / 1296.0);
    };
    const y = try RankOne.init(2, 12);
    try t.expectEqual(-589680, (try y.dyadic(0, 4095)).exp);
    try t.expect(try y.penalty(1) > 12);
    try t.expect(!((try x.entry(0, 3)).n.multiple(6, -11)));
}

test "the three branch cases and progress of the exact return expansion" {
    const t = std.testing;
    const p = try Expansion.init(32, 1000, 128, 3, 1, 5);
    try t.expectEqual(40, p.generations);
    try t.expectEqual(25, p.threshold);
    try t.expect(p.discardInitial(96000));
    try t.expectEqual(Action.retain, try p.classify(20, 180, p.cutoff + 1));
    try t.expectEqual(Action.absolute, try p.classify(20, 181, p.cutoff));
    try t.expectEqual(Action.expand, try p.classify(20, 181, p.cutoff + 1));
    try t.expect(p.latticeWord(p.cutoff + 1, 24) and !p.latticeWord(p.cutoff + 1, 25));
    try t.expectError(error.InsufficientPrecision, p.classify(201, 0, p.cutoff + 1));
    try t.expect(p.historyBits() > @as(f64, @floatFromInt(p.blocks)));
    const z = Q.int(-2);
    const a = try Q.init(-17, 8);
    for (1..13) |l| for (1..l + 1) |r| {
        const parts = try splitPower(z, a, l, r);
        try t.expect((try parts.integral_words.add(parts.returned)).eql(try alg.Ops(Q).pow(try z.sub(a), l)));
        try t.expect(parts.integral_words.multiple(2, -3 * @as(i64, @intCast(r - 1))));
    };
}
