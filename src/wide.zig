//! Sparse arbitrary-length dyadic sums. Storage depends on the number
//! of occupied bits, not on the distance between the extreme exponents.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
pub const Atom = struct { m: i128, exp: i64 };
pub const Digit = struct { exp: i64, sign: i8 };
pub const Sum = struct {
    digits: std.ArrayList(Digit) = .empty,
    pub fn deinit(s: *Sum, a: A) void {
        s.digits.deinit(a);
        s.* = .{};
    }
    // At most one signed unit per exponent. The top unit determines
    // sign, the bottom unit determines the exact 2-adic valuation.
    fn unit(s: *Sum, a: A, e0: i64, sign: i8) !void {
        var e = e0;
        while (true) {
            var lo: usize = 0;
            var hi = s.digits.items.len;
            while (lo < hi) {
                const mid = lo + (hi - lo) / 2;
                if (s.digits.items[mid].exp < e) lo = mid + 1 else hi = mid;
            }
            if (lo == s.digits.items.len or s.digits.items[lo].exp != e)
                return s.digits.insert(a, lo, .{ .exp = e, .sign = sign });
            const old = s.digits.orderedRemove(lo);
            if (old.sign != sign) return;
            e = try math.add(i64, e, 1);
        }
    }
    pub fn add(s: *Sum, a: A, x: Atom, negative: bool) !void {
        var bits = @abs(x.m);
        while (bits != 0) {
            const e = try math.add(i64, x.exp, @ctz(bits));
            try s.unit(a, e, if ((x.m < 0) != negative) -1 else 1);
            bits &= bits - 1;
        }
    }
    pub fn append(s: *Sum, a: A, other: Sum, negative: bool) !void {
        for (other.digits.items) |d| try s.unit(a, d.exp, if (negative) -d.sign else d.sign);
    }
    pub fn signum(s: Sum) i8 {
        return if (s.digits.getLastOrNull()) |v| v.sign else 0;
    }
    pub fn divisible(s: Sum, level: i64) bool {
        return s.digits.items.len == 0 or s.digits.items[0].exp >= level;
    }
    pub fn small(s: Sum, a: A, level: i64) !bool {
        if (level < 0) return error.InvalidPrecision;
        var delta = Sum{};
        defer delta.deinit(a);
        try delta.append(a, s, s.signum() < 0);
        try delta.unit(a, -level, -1);
        return delta.signum() <= 0;
    }
    pub fn eql(s: Sum, a: A, t: Sum) !bool {
        var diff = Sum{};
        defer diff.deinit(a);
        try diff.append(a, s, false);
        try diff.append(a, t, true);
        return diff.signum() == 0;
    }
};

test "sparse carries, cancellation, exact threshold and wide signed coefficients" {
    const t = std.testing;
    const a = t.allocator;
    var s = Sum{};
    defer s.deinit(a);
    const e = 1_000_000_000_000;
    try s.add(a, .{ .m = math.minInt(i128), .exp = e - 127 }, false);
    try s.add(a, .{ .m = 1, .exp = -e }, false);
    try t.expectEqual(-1, s.signum());
    try s.add(a, .{ .m = 1, .exp = e }, false);
    try t.expect(try s.small(a, e));
    try s.add(a, .{ .m = 1, .exp = -e - 400 }, false);
    try t.expect(!try s.small(a, e));
    for (0..400) |i| try s.add(a, .{ .m = 1, .exp = -e - 400 + @as(i64, @intCast(i)) }, false);
    try t.expect(s.divisible(-e + 1));
    try t.expectEqual(1, s.digits.items.len);
}
