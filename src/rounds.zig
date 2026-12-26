//! Size and work estimates in §10. The input is the binary exponent
//! of h, as h tends to infinity through powers of two in §9.
//! Bounds for finite instances use exact powers of integers.
const std = @import("std");
const math = std.math;
const t = std.testing;
const repack = @import("repack.zig");
const halving = @import("halving.zig");

/// A nonnegative integer raised to a power of at most 500. All 64,000
/// significant bits fit even when the base is the largest u128.
const Raised = struct {
    limbs: [1000]u64 = undefined,
    len: usize,
    fn set(out: *Raised, base: anytype, n: u16) void {
        const T = @TypeOf(base);
        const Product = std.meta.Int(.unsigned, @bitSizeOf(T) + 64);
        std.debug.assert(@as(usize, n) * @bitSizeOf(T) <= 64000);
        out.len = 1;
        out.limbs[0] = 1;
        for (0..n) |_| {
            var carry: T = 0;
            for (out.limbs[0..out.len]) |*digit| {
                const next = @as(Product, digit.*) * base + carry;
                digit.* = @truncate(next);
                carry = @intCast(next >> 64);
            }
            while (carry != 0) {
                out.limbs[out.len] = @truncate(carry);
                out.len += 1;
                carry >>= 64;
            }
        }
    }
    fn bits(x: *const Raised) usize {
        return 64 * x.len - @clz(x.limbs[x.len - 1]);
    }
    fn word(x: *const Raised, i: usize) u64 {
        return if (i < x.len) x.limbs[i] else 0;
    }
    fn aligned(x: *const Raised, i: usize, shift: usize) u64 {
        if (i < shift / 64) return 0;
        const j = i - shift / 64;
        const rem: u6 = @intCast(shift % 64);
        const a = x.word(j) << rem;
        if (rem == 0 or j == 0) return a;
        return a | (x.word(j - 1) >> (0 -% rem));
    }
};

/// Compare x^d * 2^left with y^d * 2^right without storing zero padding.
fn compare(x: u128, left: u256, y: u128, right: u256, d: u16) math.Order {
    return compareFull(u128, x, left, y, right, d);
}

fn compareFull(comptime T: type, x: T, left: u256, y: T, right: u256, d: u16) math.Order {
    std.debug.assert(d > 0 and @as(usize, d) * @bitSizeOf(T) <= 64000);
    if (x == 0 or y == 0) return math.order(x, y);
    if (left == right) return math.order(x, y);
    if (left > right and left - right >= 64000) return .gt;
    if (right > left and right - left >= 64000) return .lt;
    var a: Raised = undefined;
    var b: Raised = undefined;
    a.set(x, d);
    b.set(y, d);
    const base = @min(left, right);
    const l: usize = @intCast(left - base);
    const r: usize = @intCast(right - base);
    const size = a.bits() + l;
    if (size != b.bits() + r) return math.order(size, b.bits() + r);
    var i = (size + 63) / 64;
    while (i != 0) {
        i -= 1;
        const u = a.aligned(i, l);
        const v = b.aligned(i, r);
        if (u != v) return math.order(u, v);
    }
    return .eq;
}

/// Positive fractional powers of h appearing in Lemma 10.1. For the
/// reciprocal bounds use saves or compare a nonnegative overhead to S.
pub const Exponent = enum(u16) {
    growth = 2,
    messages = 10,
    cuts = 30,
    uniform_work = 40,
    surviving_high = 48,
    initial_high = 50,
    metadata = 70,
    candidates = 100,
    bundle = 250,
    padding = 252,
    digits = 300,
    dictionary = 800,
    const Fraction = struct { num: u16, den: u16 };
    fn fraction(e: Exponent) Fraction {
        const j = @intFromEnum(e);
        const g = math.gcd(j, 1000);
        return .{ .num = j / g, .den = 1000 / g };
    }
    /// x ≤ s h^e.
    pub fn fits(e: Exponent, log_h: u192, x: u128, s: u128) bool {
        const q = e.fraction();
        return compare(x, 0, s, @as(u256, q.num) * log_h, q.den) != .gt;
    }
    /// x ≤ s h^(-e).
    pub fn saves(e: Exponent, log_h: u192, x: u128, s: u128) bool {
        const q = e.fraction();
        return compare(x, @as(u256, q.num) * log_h, s, 0, q.den) != .gt;
    }
    /// ceil(h^e), including exact powers. Only needs to materialize
    /// the result when it fits in 128 bits.
    pub fn ceiling(e: Exponent, log_h: u192) !u128 {
        const q = e.fraction();
        const j = @as(u256, q.num) * log_h;
        const bits = j / q.den;
        if (bits >= 128) return error.Overflow;
        const seed = @as(u128, 1) << @intCast(bits);
        if (j % q.den == 0) return seed;
        var lo = seed;
        var hi = if (bits == 127) @as(u128, math.maxInt(u128)) else seed * 2;
        if (compare(1, j, hi, 0, q.den) == .gt) return error.Overflow;
        while (hi - lo > 1) {
            const mid = lo + (hi - lo) / 2;
            if (compare(1, j, mid, 0, q.den) == .gt) lo = mid else hi = mid;
        }
        return hi;
    }
};

test "all comparison boundaries agree with exact powers" {
    inline for (std.meta.fields(Exponent)) |entry| {
        const e: Exponent = @enumFromInt(entry.value);
        const f = e.fraction();
        try t.expect(f.den <= 500);
        const height = f.den;
        const factor: u128 = @as(u128, 1) << @intCast(f.num);
        try t.expectEqual(factor, try e.ceiling(height));
        try t.expect(e.fits(height, factor, 1));
        try t.expect(!e.fits(height, factor + 1, 1));
        try t.expect(e.saves(height, 1, factor));
        try t.expect(!e.saves(height, 1, factor - 1));
        try t.expect(e.saves(math.maxInt(u192), 0, 0));
        try t.expectError(error.Overflow, e.ceiling(math.maxInt(u192)));
    }
}
test "nonintegral exponents and large operands stay exact" {
    const max = math.maxInt(u128);
    try t.expectEqual(3, try Exponent.padding.ceiling(6));
    try t.expect(Exponent.cuts.saves(5, 9, 10));
    try t.expect(!Exponent.cuts.saves(6, 9, 10));
    try t.expect(!Exponent.growth.fits(499, max, max / 2));
    try t.expect(Exponent.growth.fits(501, max, max / 2));
    try t.expect(!Exponent.growth.fits(500, max, max / 2));
    try t.expect(Exponent.growth.fits(500, max - 1, max / 2));
    try t.expectEqual(math.Order.eq, compare(1, 640, 16, 0, 160));
    try t.expectEqual(math.Order.eq, compare(3, 731, 6, 231, 500));
    try t.expectEqual(math.Order.lt, compare(3, 730, 6, 231, 500));
    try t.expectEqual(math.Order.gt, compare(3, 732, 6, 231, 500));
}

/// A growth factor ≤ 2^growth per round, constants ≤ 2^fixed,
/// and a common polylogarithm (1+log₂ h)^logs. The fixed bound
/// includes the *combined* coefficients in the cut and work estimates.
pub const Assumptions = struct {
    growth: u128,
    fixed: u128,
    logs: u64,
    header_degree: u64,
    replicas_power: u64,

    pub fn rateDenominator(p: Assumptions) u256 {
        return 2000 * (@as(u256, p.growth) + 1);
    }
    /// A sufficient height for the selected number of rounds. All
    /// powers are kept symbolic, including the replica count h^K.
    pub fn minimum(p: Assumptions, n: u64) !u192 {
        if (p.replicas_power <= p.header_degree) return error.ReplicaPower;
        const unit = @max(256, 2 * @as(u256, p.fixed), 192 * @as(u256, p.logs));
        return math.cast(u192, @max(1000 * unit, p.rateDenominator() * n)) orelse error.Overflow;
    }

    pub fn calibrate(p: Assumptions, log_h: u192) !Plan {
        if (log_h < try p.minimum(0)) return error.HeightTooSmall;
        const u = log_h / 1000;
        return .{
            .assumptions = p,
            .log_h = log_h,
            .unit = u,
            .rounds = @intCast(log_h / p.rateDenominator()),
            .replicas_log = @as(u256, log_h) * p.replicas_power,
            .bundle_log = log_h / 4,
            .high_log = log_h / 20,
            .remaining_high_log = 49 * u,
            .padding_log = upperLog(log_h, .padding),
            .digit_log = upperLog(log_h, .digits),
            .key_log = upperLog(log_h, .dictionary),
            .cut_saving_log = 30 * (u + 1),
            .record_saving_log = 70 * (u + 1),
            .message_saving_log = 10 * (u + 1),
        };
    }
};

/// Round a positive power to the next dyadic value.
pub fn upperLog(log_h: u192, e: Exponent) u192 {
    return @intCast((@as(u256, log_h) * @intFromEnum(e) + 999) / 1000);
}

pub const Plan = struct {
    assumptions: Assumptions,
    log_h: u192,
    unit: u192,
    rounds: u192,
    replicas_log: u256,
    bundle_log: u192,
    high_log: u192,
    remaining_high_log: u192,
    padding_log: u192,
    digit_log: u192,
    key_log: u192,
    cut_saving_log: u192,
    record_saving_log: u192,
    message_saving_log: u192,

    pub fn validate(self: Plan) !void {
        if (!std.meta.eql(self, try self.assumptions.calibrate(self.log_h))) return error.InvalidPlan;
    }
    /// Worst-case available high bits at the start of a round.
    pub fn available(self: Plan, completed: u192) !u192 {
        try self.validate();
        if (completed > self.rounds) return error.RoundLimit;
        return self.high_log - completed * self.assumptions.growth;
    }
    /// Check an actual halving schedule against the per-round bound.
    /// The caller supplies the remaining high bits needed by the block
    /// operations after regrouping.
    pub fn permits(self: Plan, completed: u192, s: halving.Schedule, other: u128) !void {
        const free = try self.available(completed);
        if (completed == self.rounds) return error.RoundLimit;
        try s.validate();
        const required = s.high_bits + other;
        if (required > self.assumptions.growth or required > free) return error.InsufficientLanes;
    }
};

pub const Block = struct {
    size: u128,
    active: u128,
    cuts: u128,
    records: u128,
    pub fn length(b: Block) !u128 {
        return math.add(u128, try math.add(u128, b.active, b.cuts), b.records);
    }
    pub fn fromRepacking(size: u128, active: u128, records: u128, history: []const repack.Audit) !Block {
        var cut: u128 = 0;
        for (history) |step| cut = try math.add(u128, cut, step.padded_width);
        return .{ .size = size, .active = active, .cuts = cut, .records = records };
    }
};
pub const Totals = struct {
    size: u128 = 0,
    active: u128 = 0,
    cuts: u128 = 0,
    records: u128 = 0,
    messages: u128 = 0,
};

/// Check (10.8), the metadata allowance in each block, and the global
/// communication bound. All shared strings are charged once.
pub fn communication(log_h: u192, final: halving.Reference, blocks: []const Block) !Totals {
    var r = Totals{};
    for (blocks) |b| {
        if (!Exponent.metadata.saves(log_h, b.records, b.size)) return error.Metadata;
        r.size = try math.add(u128, r.size, b.size);
        r.active = try math.add(u128, r.active, b.active);
        r.records = try math.add(u128, r.records, b.records);
        r.cuts = try math.add(u128, r.cuts, b.cuts);
        r.messages = try math.add(u128, r.messages, try b.length());
    }
    const cap = if (final.shift >= 128) 0 else final.numerator >> @intCast(final.shift);
    if (r.active > cap) return error.Active;
    if (!Exponent.cuts.saves(log_h, r.cuts, r.size)) return error.Cuts;
    // Clear the denominator before evaluating (W − X*)^100 h ≤ S^100.
    const excess = (@as(u384, r.messages) << final.shift) -| final.numerator;
    if (compareFull(u384, excess, log_h, r.size, @as(u256, 100) * final.shift, 100) == .gt) return error.Messages;
    return r;
}

test "symbolic order and the high bits remaining throughout" {
    const params = Assumptions{ .growth = 37, .fixed = 300, .logs = 2, .header_degree = 5, .replicas_power = 6 };
    const min = try params.minimum(11);
    try t.expectEqual(836000, min);
    const p = try params.calibrate(min);
    try p.validate();
    try t.expectEqual(11, p.rounds);
    try t.expectEqual(5016000, p.replicas_log);
    try t.expectEqual(41800, p.high_log);
    const s = halving.Schedule.init(2, 2, 5);
    try p.permits(10, s, 4);
    try t.expectError(error.InsufficientLanes, p.permits(10, s, 5));
    try t.expectError(error.RoundLimit, p.permits(11, s, 0));
    try t.expect((try p.available(11)) >= p.remaining_high_log);
    try t.expectError(error.HeightTooSmall, params.calibrate(599999));
    var changed = p;
    changed.padding_log -= 1;
    try t.expectError(error.InvalidPlan, changed.validate());
    const huge = try params.calibrate(math.maxInt(u192));
    try huge.validate();
    try t.expect((try huge.available(huge.rounds)) >= huge.remaining_high_log);
    var large = params;
    large.growth = math.maxInt(u128);
    try t.expectError(error.Overflow, large.minimum(math.maxInt(u64)));
}

test "the cut sum and metadata use different margins" {
    var blocks = [_]Block{ .{ .size = 128, .active = 80, .cuts = 31, .records = 1 }, .{ .size = 256, .active = 16, .cuts = 17, .records = 2 } };
    const final = halving.Reference{ .numerator = 193, .shift = 1 };
    const r = try communication(100, final, &blocks);
    try t.expectEqual(147, r.messages);
    try t.expectEqual(48, r.cuts);
    blocks[0].cuts += 1;
    try t.expectError(error.Cuts, communication(100, final, &blocks));
    blocks[0].records += 1;
    try t.expectError(error.Metadata, communication(100, final, &blocks));
    blocks[0].records -= 1;
    blocks[0].active += 1;
    try t.expectError(error.Active, communication(100, final, &blocks));
    try t.expectError(error.Messages, communication(0, .{ .numerator = 0 }, &.{.{ .size = 1, .records = 1, .cuts = 1, .active = 0 }}));
}

test "the fractional part of the reference remains available to messages" {
    const b = [_]Block{.{ .size = 1, .cuts = 1, .records = 1, .active = 0 }};
    try t.expectError(error.Messages, communication(0, .{ .numerator = 1, .shift = 1 }, &b));
    try t.expectEqual(2, (try communication(0, .{ .numerator = 3, .shift = 1 }, &b)).messages);
    const c = [_]Block{.{ .size = 128, .cuts = 16, .records = 1, .active = 0 }};
    try t.expectEqual(17, (try communication(100, .{ .numerator = 1, .shift = 255 }, &c)).messages);
}
