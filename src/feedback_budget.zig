//! Symbolic integer scales for §15. The public parameter n means
//! h = 2^n and V = 2^h. Exponents containing h stay symbolic even
//! when h itself is too large for the host. No logarithm uses f64.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const Big = math.big.int.Managed;
const Power = @import("stage_descent_schedule.zig").Power;

pub const Exponent = struct {
    n: u32,
    base: enum { zero, h, tile },
    offset: i128,

    pub fn value(x: Exponent) !i128 {
        if (x.base == .zero) return x.offset;
        if (x.n >= 127) return error.Overflow;
        const h = @as(i128, 1) << @intCast(x.n);
        const b = if (x.base == .h) h else 2 * @divFloor(h, 5) + @divFloor(2 * @mod(h, 5), 5);
        return math.add(i128, b, x.offset);
    }
};

/// coefficient × 2^exponent
pub const Amount = struct {
    coefficient: u128 = 1,
    exponent: Exponent,

    pub fn value(x: Amount) !u128 {
        if (x.coefficient == 0) return 0;
        const k = try x.exponent.value();
        if (k < 0) return error.NonIntegral;
        if (k >= 128 or @clz(x.coefficient) < k) return error.Overflow;
        return x.coefficient << @intCast(k);
    }
};

/// multiplier × 2^shift × ceil(2^(integer + numerator/denominator)).
pub const Rounded = struct {
    multiplier: u32 = 1,
    shift: i128,
    integer: Exponent,
    numerator: u128,
    denominator: u16,
};

pub const Parameters = struct {
    axes: u32,
    /// σ = 2^-r.
    r: u32,
    K: u32,
    A: u32,
    c0: u32,
    c: u32,
    a: Power,
    epsilon: Power,
    /// Positive integral C_S.
    C: u32,

    pub fn check(p: Parameters) !void {
        if (p.axes == 0 or p.C == 0 or p.c0 >= p.c or p.K <= 100 * @as(u64, p.c) or p.A <= 10 * @as(u64, p.c))
            return error.InvalidParameter;
        if (p.r < 14 or p.a.q == 0 or p.epsilon.p == 0 or p.epsilon.q == 0 or
            10 * @as(u64, p.epsilon.p) * p.a.q >= @as(u64, p.a.p) * p.epsilon.q or
            200 * @as(u64, p.epsilon.p) >= p.epsilon.q) return error.InsufficientSlack;
    }

    /// The uniform sufficient condition 512 Δ < δ 2^r.
    pub fn gap(p: Parameters, delta: Power, width: u64) !void {
        try p.check();
        if (delta.p == 0 or delta.q == 0) return error.InvalidParameter;
        if (p.r < 96 and 512 * @as(u128, width) * delta.q >= @as(u128, delta.p) << @intCast(p.r))
            return error.InsufficientGap;
    }
};

fn plain(n: u32, x: i128) Exponent {
    return .{ .n = n, .base = .zero, .offset = x };
}
fn affine(n: u32, x: i128) Exponent {
    return .{ .n = n, .base = .h, .offset = x };
}

/// Test h ≥ x. The right side is always bounded in the formulas below.
fn large(n: u32, x: i128) bool {
    return x <= 0 or n >= 127 or @as(i128, 1) << @intCast(n) >= x;
}

/// ceil(log₂(C 2^(u/v))). Raise to v before taking the bit length.
fn logCeil(a: A, C: u32, u: u128, v: u16) !u128 {
    const bits: u128 = if (math.isPowerOfTwo(C)) @as(u128, math.log2_int(u32, C)) * v else exact: {
        var z = try Big.initSet(a, C);
        defer z.deinit();
        try z.pow(&z, v);
        break :exact z.bitCountAbs();
    };
    return math.divCeil(u128, try math.add(u128, bits, u), v);
}

pub const Budget = struct {
    n: u32,
    parameters: Parameters,
    V: Amount,
    T: Amount,
    H: Amount,
    P: Amount,
    e: Amount,
    p: Amount,
    E: Amount,
    lambda: Amount,
    pw: Amount,
    intervals: Amount,
    Q: Amount,
    advice: Amount,
    auxiliary: Amount,
    steps: Amount,
    worker_steps: Amount,
    source_bits: Amount,
    word_bits: Amount,
    tile: Amount,
    /// Base s, total S, rounded depth N, exact X_* and precision z.
    base: Rounded,
    total: Rounded,
    depth: u128,
    X: Rounded,
    z: Amount,

    pub fn init(a: A, p0: Parameters, n: u32) !Budget {
        try p0.check();
        if (n == 0 or n >= 1 << 30) return error.InvalidHeight;
        const m: i128 = n;
        const t = m * m * m * m;
        const H = m * p0.K;
        const pins = m * p0.A;
        const radius: i128 = math.log2_int_ceil(u64, 64 * @as(u64, p0.axes));
        const r: i128 = p0.r;
        const basic = m * p0.c;
        // H divides T and each of the per-factor budgets. These are
        // validated before using the exact shifts instead of subtraction
        // truncated at zero.
        if (H > t or !large(n, pins + H + @max(r, radius)) or !large(n, pins + 2 * H - basic) or
            H - 20 * basic <= r) return error.Unaligned;
        const e = t - pins;
        const base_log = e - H;
        const u = 2 * @as(u128, n) * p0.epsilon.p;
        const v = p0.epsilon.q;
        const k = try logCeil(a, p0.C, u, v);
        const N = 8 + @as(u128, p0.r) + k;
        if (N * p0.a.q > @as(u128, p0.a.p) * n) return error.InsufficientDepth;
        // The integer ceil in S cannot raise this N. With nonintegral
        // u/v the two v-th powers (2^k)^v and C^v 2^u differ by at least
        // 1. Thus the gap is ≥ 1/(v·2^(k(v-1))). The rounding increment
        // is less than C·2^(-base_log-h).
        if (u % v != 0 and !math.isPowerOfTwo(p0.C)) {
            const separation = k * (v - 1) + math.log2_int_ceil(u64, @as(u64, v) * p0.C);
            if (!large(n, @as(i128, @intCast(separation)) - base_log)) return error.InconclusiveRounding;
        }
        const outer: i128 = @intCast(try math.divCeil(u128, u, v));
        // Sufficient finite checks for s ≥ V^.9 and S ≤ V^1.2.
        if (!large(n, -10 * base_log) or !large(n, @divFloor(5 * (e + outer) + 1, 2)))
            return error.InsufficientScale;
        const base = Rounded{ .shift = 0, .integer = affine(n, base_log), .numerator = u, .denominator = v };
        var total = base;
        total.shift = H;
        var X = total;
        X.multiplier = p0.C;
        X.shift -= @intCast(N);
        return .{
            .n = n,
            .parameters = p0,
            .V = .{ .exponent = affine(n, 0) },
            .T = .{ .exponent = plain(n, t) },
            .H = .{ .exponent = plain(n, H) },
            .P = .{ .exponent = affine(n, -pins) },
            .e = .{ .exponent = affine(n, e) },
            .p = .{ .exponent = affine(n, -pins - radius) },
            .E = .{ .coefficient = p0.axes, .exponent = affine(n, e - radius) },
            .lambda = .{ .exponent = affine(n, e - r) },
            .pw = .{ .exponent = affine(n, 4 - pins - r) },
            .intervals = .{ .exponent = plain(n, n / 20) },
            .Q = .{ .exponent = plain(n, H - @as(i128, n / 20)) },
            .advice = .{ .exponent = affine(n, e - H + basic) },
            .auxiliary = .{ .exponent = affine(n, e - H + 10 * basic) },
            .steps = .{ .exponent = affine(n, e - H + 20 * basic) },
            .worker_steps = .{ .exponent = affine(n, -m * p0.c0) },
            .source_bits = .{ .exponent = plain(n, 2 * m) },
            .word_bits = .{ .exponent = plain(n, m + 7) },
            .tile = .{ .exponent = .{ .n = n, .base = .tile, .offset = 0 } },
            .base = base,
            .total = total,
            .depth = N,
            .X = X,
            .z = .{ .coefficient = 20 * @as(u128, p0.axes), .exponent = affine(n, e - radius) },
        };
    }

    pub fn verify(s: Budget, a: A, p0: Parameters, n: u32) !void {
        if (!std.meta.eql(s, try init(a, p0, n))) return error.InvalidBudget;
    }
};

/// The same depth calculation for directly represented graph sizes.
/// X is exactly numerator / 2^depth. The inequalities are checked
/// by integer products even if the numerator does not fit a word.
pub const Depth = struct {
    numerator: u128,
    depth: u8,

    pub fn init(C: u64, S: u64, lambda: u64) !Depth {
        if (C == 0 or S == 0 or lambda == 0) return error.InvalidParameter;
        const num = @as(u128, C) * S;
        const target = 256 * @as(u256, num);
        if (target <= lambda) return error.InsufficientScale;
        var span: u256 = lambda;
        var k: u8 = 0;
        while (span < target) {
            span <<= 1;
            k += 1;
        }
        if (!(span >= target and span < 2 * target)) return error.InsufficientDepth;
        return .{ .numerator = num, .depth = k };
    }

    pub fn ceil(x: Depth) !u128 {
        if (x.depth >= 128) return @intFromBool(x.numerator != 0);
        return math.divCeil(u128, x.numerator, @as(u128, 1) << @intCast(x.depth));
    }
};

test "all controller capacities stay symbolic for h = 2^4096" {
    const t = std.testing;
    const a = t.allocator;
    const p = Parameters{ .axes = 3, .r = 14, .K = 102, .A = 12, .c0 = 0, .c = 1, .a = try Power.init(1, 1), .epsilon = try Power.init(1, 300), .C = 3 };
    try p.gap(try Power.init(1, 2), 2);
    try t.expectError(error.InsufficientGap, p.gap(try Power.init(1, 1000), 2));
    var b = try Budget.init(a, p, 32);
    try b.verify(a, p, 32);
    try t.expectEqual(24, b.depth);
    try t.expectEqual(2, try b.intervals.value());
    try t.expectEqual(4, try b.pw.exponent.value() + try b.T.exponent.value() - try b.lambda.exponent.value());
    try t.expectEqual(3, b.E.coefficient);
    try t.expectEqual(60, b.z.coefficient);
    try t.expectError(error.Overflow, b.E.value());
    b.depth += 1;
    try t.expectError(error.InvalidBudget, b.verify(a, p, 32));
    const huge = try Budget.init(a, p, 4096);
    try t.expectEqual(51, huge.depth);
    try t.expectError(error.Overflow, huge.V.exponent.value());
    try t.expectError(error.Unaligned, Budget.init(a, p, 3));
}

test "second compressor depth handles exact powers and 128-bit products" {
    const t = std.testing;
    const x = try Depth.init(3, 1024, 512);
    try t.expectEqual(11, x.depth);
    try t.expectEqual(2, try x.ceil());
    const y = try Depth.init(1, 1, 128);
    try t.expectEqual(1, y.depth);
    try t.expectEqual(1, try y.ceil());
    const z = try Depth.init(math.maxInt(u64), math.maxInt(u64), 1);
    try t.expectEqual(136, z.depth);
    try t.expectEqual(1, try z.ceil());
}
