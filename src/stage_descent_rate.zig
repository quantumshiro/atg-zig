//! The size recurrence in §14, with h = 2ⁿ and rational exponents.
//! The finite test uses ceilings for W₀ and floors for integer stage
//! sizes. Outward rounding certifies every returned comparison.
const std = @import("std");
const math = std.math;
const clock = @import("stage_descent_schedule.zig");
const Power = clock.Power;
const A = std.mem.Allocator;
const bits = 320;
const scale: u1024 = 1 << bits;

const Interval = struct {
    lo: u1024,
    hi: u1024,
    strict: bool,

    fn int(x: u1024) Interval {
        return .{ .lo = x * scale, .hi = x * scale, .strict = false };
    }

    fn mul(x: Interval, y: Interval) Interval {
        return .{
            .lo = (x.lo * y.lo) >> bits,
            .hi = (x.hi * y.hi + scale - 1) >> bits,
            .strict = true,
        };
    }

    fn root(x: Interval) Interval {
        const lo: u1024 = math.sqrt(x.lo << bits);
        const hi: u1024 = math.sqrt(x.hi << bits);
        return .{ .lo = lo, .hi = hi + @as(u1024, @intFromBool(hi * hi < x.hi << bits)), .strict = true };
    }

    /// x · 2^(p/q) in units of 2^-bits. A fractional power of two
    /// cannot be dyadic. This gives a strict enclosure even if the
    /// endpoints happen to lie on integer boundaries.
    fn term(x: u128, p: i128, q: u64) !Interval {
        if (x == 0) return int(0);
        const integral = @divFloor(p, @as(i128, q));
        if (integral >= 128) return error.Overflow;
        if (integral < -bits - 128) return .{ .lo = 0, .hi = 1, .strict = true };
        var rest: u128 = @intCast(@mod(p, @as(i128, q)));
        var result = int(1);
        var factor = int(2);
        for (0..bits) |_| {
            if (rest == 0) break;
            factor = factor.root();
            rest *= 2;
            if (rest >= q) {
                result = result.mul(factor);
                rest -= q;
            }
        }
        // Convexity gives 2^t ≤ 1+t for 0 ≤ t ≤ 1.
        if (rest != 0) result = result.mul(.{ .lo = scale, .hi = scale + 1, .strict = true });
        result.lo *= x;
        result.hi *= x;
        if (integral >= 0) {
            result.lo <<= @intCast(integral);
            result.hi <<= @intCast(integral);
        } else {
            const r: u10 = @intCast(-integral);
            result.lo >>= r;
            result.hi = (result.hi + (@as(u1024, 1) << r) - 1) >> r;
            result.strict = result.strict or result.lo != result.hi;
        }
        return result;
    }

    fn plus(x: Interval, y: Interval) Interval {
        return .{ .lo = x.lo + y.lo, .hi = x.hi + y.hi, .strict = x.strict or y.strict };
    }

    fn rounded(x: Interval, direction: clock.Rounding) !u128 {
        const bias: u1024 = if (direction == .down) 0 else scale - 1;
        const lo = (x.lo + bias + @as(u1024, @intFromBool(direction == .up and x.strict))) >> bits;
        const hi = (x.hi + bias - @as(u1024, @intFromBool(direction == .down and x.strict))) >> bits;
        if (lo != hi) return error.InconclusiveRounding;
        return math.cast(u128, lo) orelse error.Overflow;
    }
};

pub const Step = struct {
    before: u128,
    initial_budget: u128,
    after: u128,
};

pub const Rates = struct {
    n: u32,
    e: u128,
    a: Power,
    kappa: Power,
    epsilon: Power,

    pub fn check(r: Rates) !void {
        if (r.n == 0 or r.e == 0 or r.kappa.q == 0 or r.kappa.p == 0 or r.a.q == 0 or r.epsilon.q == 0)
            return error.InvalidParameter;
        const k: u64 = r.kappa.p;
        const q: u64 = r.kappa.q;
        if (10 * k * r.a.q >= @as(u64, r.a.p) * q or 8 * k * r.epsilon.q >= @as(u64, r.epsilon.p) * q)
            return error.InsufficientSlack;
    }

    /// Fixed choice j > A/(a-4κ) used in the proof.
    pub fn rounds(r: Rates, height_loss: u32) !u128 {
        try r.check();
        const rate = @as(u128, r.a.p) * r.kappa.q - 4 * @as(u128, r.kappa.p) * r.a.q;
        return @as(u128, height_loss) * r.a.q * r.kappa.q / rate + 1;
    }

    fn bound(r: Rates, y: u128, m: u8, direction: clock.Rounding) !u128 {
        const p = @as(i128, m) * r.kappa.p * r.n;
        const v = try Interval.term(r.e, p, r.kappa.q);
        const u = try Interval.term(y, p * r.a.q - @as(i128, r.a.p) * r.kappa.q * r.n, @as(u64, r.a.q) * r.kappa.q);
        return v.plus(u).rounded(direction);
    }

    pub fn step(r: Rates, y: u128) !Step {
        try r.check();
        if (y < r.e) return error.InvalidBounds;
        return .{ .before = y, .initial_budget = try r.bound(y, 2, .up), .after = try r.bound(y, 4, .down) };
    }

    pub fn target(r: Rates, include_switches: bool) !u128 {
        try r.check();
        const q = @as(u64, r.epsilon.q) * @as(u64, if (include_switches) 1 else 2);
        return (try Interval.term(r.e, @as(i128, r.epsilon.p) * r.n, q)).rounded(.down);
    }

    /// Start at TV = e h^A, stop when the bound first reaches e h^(ε/2).
    /// Small instances may fail either numerical test of eventual decay.
    pub fn plan(r: Rates, a: A, height_loss: u32) ![]Step {
        const count = try r.rounds(height_loss);
        const limit = try r.target(false);
        const shift = try math.mul(usize, r.n, height_loss);
        var y = try (clock.Factored{ .coefficient = r.e, .exponent = shift }).value();
        var steps: std.ArrayList(Step) = .empty;
        defer steps.deinit(a);
        while (y > limit) {
            const next = try r.step(y);
            if (next.after >= y or steps.items.len >= count) return error.InsufficientScale;
            try steps.append(a, next);
            y = next.after;
        }
        return steps.toOwnedSlice(a);
    }
};

test "dyadic cutoffs and strict fractional budget, without floating point" {
    const t = std.testing;
    const a = t.allocator;
    const r = Rates{ .n = 4, .e = 8, .a = try Power.init(1, 1), .kappa = try Power.init(1, 16), .epsilon = try Power.init(1, 1) };
    try t.expectEqual(Step{ .before = 64, .initial_budget = 17, .after = 24 }, try r.step(64));
    const p = try r.plan(a, 1);
    defer a.free(p);
    try t.expectEqual(1, p.len);
    try t.expectEqual(128, p[0].before);
    try t.expectEqual(32, p[0].after);
    try t.expectEqual(32, try r.target(false));
    try t.expectEqual(128, try r.target(true));
    const zero = try r.plan(a, 0);
    defer a.free(zero);
    try t.expectEqual(0, zero.len);
}

test "outward rounding of rational powers and a sub-unit positive tail" {
    const t = std.testing;
    const x = try Interval.term(100, 1, 3);
    try t.expectEqual(125, try x.rounded(.down));
    try t.expectEqual(126, try x.rounded(.up));
    const y = Interval.int(1).plus(try Interval.term(1, -2000, 1));
    try t.expectEqual(1, try y.rounded(.down));
    try t.expectEqual(2, try y.rounded(.up));
    try t.expectError(error.Overflow, Interval.term(1, 128, 1));
    var r = Rates{ .n = 1, .e = 8, .a = try Power.init(1, 1), .kappa = try Power.init(1, 16), .epsilon = try Power.init(1, 1) };
    try t.expectError(error.InsufficientScale, r.plan(t.allocator, 3));
    r.kappa = try Power.init(1, 10);
    try t.expectError(error.InsufficientSlack, r.step(8));
}
