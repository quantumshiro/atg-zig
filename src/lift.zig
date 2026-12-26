//! Lemma 6.2. Finite short tests from an accurate power, including
//! the denominator penalty. The caller supplies the spectral hypothesis
//! or actual restrictions. The rate theorem is in AtgCheck.Lift.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const Q = @import("algebra.zig").Rational;
const Sum = @import("wide.zig").Sum;
pub const colors = @import("lift_colors.zig");
pub const bank = @import("lift_bank.zig");

fn times(x: u128, y: u128) !u128 {
    return math.mul(u128, x, y);
}
fn plus(x: u128, y: u128) !u128 {
    return math.add(u128, x, y);
}
fn bits(x: u128) u8 {
    return if (x < 2) 0 else 128 - @as(u8, @clz(x - 1));
}

pub const Errors = union(enum) {
    absolute,
    divisible: struct { radix: u32 = 2, denominator: u64 },

    pub fn groups(self: Errors) u128 {
        return switch (self) {
            .absolute => 1,
            .divisible => |d| @as(u128, d.denominator) + 1,
        };
    }
    pub fn radix(self: Errors) !u32 {
        if (self == .absolute) return 2;
        if (self.divisible.radix < 2) return error.InvalidRadix;
        return self.divisible.radix;
    }
};

/// The bound for a group of s positions is copies * (s+1)^degree * 2^s.
/// copies and degree refer to the fixed batch of local maps.
pub const Growth = struct {
    copies: u64,
    degree: u64,

    fn overhead(self: Growth, b: u128, groups: u128) !u128 {
        const one = try plus(bits(@as(u128, self.copies) + 1), try times(self.degree, bits(try plus(b, 1))));
        return times(one, groups);
    }
};

pub const Request = struct {
    /// Number of copies of the chosen block.
    copies: u128,
    /// log2 of the number of entries, rounded up.
    format_bits: u128,
    /// Bound 2^q on the target and on each unscaled group row per block.
    entry_bits: u128,
    /// Bound on the integer entries of a test, over all copies together.
    test_bits: u128,
    exceptions: u128,
    errors: Errors,

    /// Sufficient precision in digits of the chosen radix.
    pub fn required(self: Request) !u128 {
        _ = try self.errors.radix();
        if (self.copies == 0 or self.exceptions > self.copies) return error.InvalidParameter;
        const extra: u128 = if (self.errors == .absolute) 2 else 1;
        const rate = try plus(extra, try plus(self.format_bits, self.entry_bits));
        const threshold = try plus(self.test_bits, try times(rate, self.copies));
        return plus(threshold / (self.exceptions / 2 + 1), 1);
    }

    pub fn plan(self: Request, precision: u128) !Plan {
        const min = try self.required();
        if (precision < min) return error.InsufficientPrecision;
        return .{ .request = self, .precision = precision, .minimum = min, .groups = self.errors.groups() };
    }
};

pub const Plan = struct {
    request: Request,
    precision: u128,
    minimum: u128,
    groups: u128,

    pub fn verify(self: Plan) !void {
        if (self.minimum != try self.request.required() or self.precision < self.minimum or self.groups != self.request.errors.groups())
            return error.InvalidBudget;
    }

    /// Smallest group whose denominator could use more than b digits.
    /// null means every possible term lies in the short lattice.
    pub fn threshold(self: Plan) ?u128 {
        if (self.groups <= 2) return null;
        return self.request.copies / (self.groups - 1) + 1;
    }

    pub fn selectorBits(self: Plan, growth: Growth) !u128 {
        try self.verify();
        const b = self.request.copies;
        const overhead = try growth.overhead(b, self.groups);
        const mask = try times(self.request.format_bits, self.request.exceptions);
        return plus(try plus(overhead, mask), try times(bits(2 * self.groups + 1), b));
    }

    /// Binary split T = A + P + N. T must be integral. No power of two
    /// is materialized to check the divisibility or denominator.
    pub fn splitWide(self: Plan, a: A, target: Sum, approximation: Sum) !WideSplit {
        try self.verify();
        if (try self.request.errors.radix() != 2) return error.InvalidRadix;
        if (!target.divisible(0)) return error.NonIntegral;
        const e = math.cast(i64, self.precision) orelse return error.Overflow;
        var diff = try target.clone(a);
        errdefer diff.deinit(a);
        try diff.append(a, approximation, true);
        var low = if (self.request.errors == .absolute) try diff.clone(a) else try diff.residue(a, e);
        errdefer low.deinit(a);
        if (!try low.small(a, e)) return error.Inaccurate;
        if (self.request.errors == .divisible) {
            const h = self.request.errors.divisible.denominator;
            if (low.valuation()) |val| if (val < 0 and @abs(val) > h) return error.DenominatorTooSmall;
        }
        try diff.append(a, low, true);
        if (!diff.divisible(e)) return error.NotDivisible;
        return .{ .high = diff, .low = low };
    }

    /// Exact split with a possibly composite radix. Both nearest integers
    /// are tried, including a negative residual exactly at a half-unit.
    pub fn split(self: Plan, target: i128, approximation: Q) !Split {
        try self.verify();
        if (approximation.den <= 0) return error.InvalidDenominator;
        const radix = try self.request.errors.radix();
        const value = try Q.int(target).sub(approximation);
        const floor = @divFloor(value.num, value.den);
        const high = if (self.request.errors == .absolute) @as(i128, 0) else blk: {
            const e: i64 = @intCast(@min(self.precision, 128));
            if (Q.int(floor).multiple(radix, e)) break :blk floor;
            if (@rem(value.num, value.den) == 0) return error.NotDivisible;
            const ceil = try math.add(i128, floor, 1);
            if (!Q.int(ceil).multiple(radix, e)) return error.NotDivisible;
            break :blk ceil;
        };
        const low = try value.sub(Q.int(high));
        if (low.num != 0) {
            var room = @as(u128, @intCast(low.den)) / @abs(low.num);
            var digits = self.precision;
            while (digits > 0) : (digits -= 1) {
                if (room < radix) return error.Inaccurate;
                room /= radix;
            }
            if (self.request.errors == .divisible) {
                const h: i64 = @intCast(@min(self.request.errors.divisible.denominator, 128));
                if (!low.multiple(radix, -h)) return error.DenominatorTooSmall;
            }
        }
        return .{ .high = high, .low = low };
    }
};

pub const Split = struct { high: i128, low: Q };
pub const WideSplit = struct {
    high: Sum,
    low: Sum,
    pub fn deinit(self: *WideSplit, a: A) void {
        self.high.deinit(a);
        self.low.deinit(a);
    }
};

/// A sufficient choice for the cofinal argument. l is the inverse
/// additional selector rate. q bounds the format and integral entries
/// per original copy and R is the requested test rate.
pub const Schedule = struct {
    n: u64,
    l: u64,
    q: u64,
    test_rate: u64,
    selector_rate: u64 = 0,
    errors: Errors,

    pub fn budget(s: Schedule) !Budget {
        _ = try s.errors.radix();
        if (s.l == 0 or s.n < 8 * @as(u128, s.l)) return error.BlockTooShort;
        const paid = try times(s.n, s.selector_rate);
        const slack = s.n / (4 * @as(u128, s.l));
        if (bits(s.errors.groups() + 1) > try plus(paid, slack)) return error.SelectorRateTooSmall;
        const step = try times(try times(4, @as(u128, s.q) + 1), s.l);
        const rate = 2 * @as(u128, s.q) + s.test_rate + 2;
        return .{ .schedule = s, .stride = step, .precision = try times(try times(try times(2, step), rate), s.n) };
    }
};

pub const Budget = struct {
    schedule: Schedule,
    stride: u128,
    precision: u128,

    pub fn repeat(self: Budget, multiplier: u128) !Plan {
        const s = self.schedule;
        const checked = try s.budget();
        if (checked.stride != self.stride or checked.precision != self.precision) return error.InvalidBudget;
        const b = try times(s.l, multiplier);
        const req = Request{ .copies = b, .entry_bits = try times(s.q, s.n), .format_bits = try times(s.q, s.n), .test_bits = try times(try times(s.test_rate, s.n), b), .exceptions = b / self.stride, .errors = s.errors };
        return req.plan(self.precision);
    }

    /// Find a multiple large enough to absorb the polynomial part of
    /// the row count. All comparisons are integer inequalities.
    pub fn choose(self: Budget, growth: Growth) !Batch {
        var j: u128 = 1;
        while (true) : (j = try times(2, j)) {
            const plan = try self.repeat(j);
            const b = plan.request.copies;
            if (try growth.overhead(b, plan.groups) > b) continue;
            const total = try times(b, self.schedule.n);
            const cost = try plan.selectorBits(growth);
            const grant = try plus(try times(self.schedule.selector_rate, total), try times(j, self.schedule.n));
            if (cost > grant) return error.InvalidBudget;
            return .{ .plan = plan, .total_power = total, .selector_bits = cost, .allowed_bits = grant };
        }
    }
};

pub const Batch = struct {
    plan: Plan,
    total_power: u128,
    selector_bits: u128,
    allowed_bits: u128,
};

test "cofinal count, stride, denominator penalty and polynomial overhead" {
    var s = Schedule{ .n = 128, .l = 8, .q = 5, .test_rate = 3, .selector_rate = 1, .errors = .{ .divisible = .{ .denominator = 500 } } };
    const b = try s.budget();
    try std.testing.expectEqual(192, b.stride);
    try std.testing.expectEqual(737280, b.precision);
    const batch = try b.choose(.{ .copies = 2, .degree = 1 });
    try batch.plan.verify();
    try std.testing.expectEqual(501, batch.plan.groups);
    try std.testing.expect(batch.selector_bits <= batch.allowed_bits);
    try std.testing.expectEqual(batch.plan.request.copies / 500 + 1, batch.plan.threshold().?);
    s.selector_rate = 0;
    try std.testing.expectError(error.SelectorRateTooSmall, s.budget());
    s.errors = .absolute;
    const small = try (try s.budget()).choose(.{ .copies = 6, .degree = 20 });
    try std.testing.expect(small.selector_bits <= small.total_power / s.l);
    try std.testing.expectEqual(null, small.plan.threshold());
    s.n = 63;
    try std.testing.expectError(error.BlockTooShort, s.budget());
}

test "composite radix and two simultaneous corrections with strict boundary" {
    var req = Request{ .copies = 1, .format_bits = 0, .entry_bits = 0, .test_bits = 0, .exceptions = 0, .errors = .{ .divisible = .{ .radix = 6, .denominator = 3 } } };
    try std.testing.expectError(error.InsufficientPrecision, req.plan(1));
    const p = try req.plan(2);
    const approx = try Q.int(37).add(try Q.init(1, 36));
    const split = try p.split(1, approx);
    try std.testing.expectEqual(-36, split.high);
    try std.testing.expect(split.low.eql(try Q.init(-1, 36)));
    try std.testing.expectError(error.NotDivisible, p.split(0, Q.int(-25)));
    try std.testing.expectError(error.Inaccurate, p.split(1, try Q.int(37).add(try Q.init(1, 35))));
    try std.testing.expectError(error.DenominatorTooSmall, p.split(0, try Q.init(1, 37)));
    req.errors.divisible.denominator = 1;
    try std.testing.expectError(error.DenominatorTooSmall, (try req.plan(2)).split(1, approx));
    req.errors = .absolute;
    try std.testing.expectError(error.Inaccurate, (try req.plan(3)).split(1, approx));
    try std.testing.expect((try (try req.plan(3)).split(1, try Q.init(9, 8))).low.eql(try Q.init(-1, 8)));
}

test "no bound on the high error, including cancellation of the common target" {
    const a = std.testing.allocator;
    var target = try Sum.fromInt(a, @as(i64, 1));
    defer target.deinit(a);
    var u = try target.clone(a);
    defer u.deinit(a);
    try u.add(a, .{ .m = 1, .exp = 1_000_000_000_000 }, true);
    try u.add(a, .{ .m = 1, .exp = -120_000 }, false);
    const req = Request{ .copies = 100, .format_bits = 3, .entry_bits = 1, .test_bits = 2, .exceptions = 0, .errors = .{ .divisible = .{ .denominator = 120_000 } } };
    var p = try req.plan(120000);
    var result = try p.splitWide(a, target, u);
    defer result.deinit(a);
    try std.testing.expectEqual(1_000_000_000_000, result.high.valuation().?);
    try std.testing.expectEqual(-120000, result.low.logFloor().?);
    try std.testing.expectEqual(-1, result.low.signum());
    p.groups += 1;
    try std.testing.expectError(error.InvalidBudget, p.splitWide(a, target, u));
}

test "checked arithmetic for large schedules" {
    const max = math.maxInt(u64);
    const s = Schedule{ .n = max, .l = max / 8, .q = max, .test_rate = max, .errors = .absolute };
    try std.testing.expectError(error.Overflow, s.budget());
    const req = Request{ .copies = math.maxInt(u128), .format_bits = max, .entry_bits = 1, .test_bits = 1, .exceptions = 0, .errors = .absolute };
    try std.testing.expectError(error.Overflow, req.required());
}

test {
    _ = bank;
    _ = colors;
}
