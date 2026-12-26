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
    pub fn validate(s: Sum) !void {
        for (s.digits.items, 0..) |d, i| {
            if ((d.sign != 1 and d.sign != -1) or (i != 0 and d.exp <= s.digits.items[i - 1].exp)) return error.InvalidDigits;
        }
    }
    // At most one signed unit per exponent. The top unit determines
    // sign, the bottom unit determines the exact 2-adic valuation.
    fn unit(s: *Sum, a: A, e0: i64, sign: i8) !void {
        var lo: usize = 0;
        var hi = s.digits.items.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (s.digits.items[mid].exp < e0) lo = mid + 1 else hi = mid;
        }
        // Find the end of the carry before modifying the list. A long run
        // requires just one move of the suffix and overflow leaves it intact.
        var end = lo;
        var e = e0;
        while (end < s.digits.items.len and s.digits.items[end].exp == e) {
            const old = s.digits.items[end];
            end += 1;
            if (old.sign != sign) return s.digits.replaceRangeAssumeCapacity(lo, end - lo, &.{});
            e = try math.add(i64, e, 1);
        }
        try s.digits.replaceRange(a, lo, end - lo, &.{.{ .exp = e, .sign = sign }});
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
        if (s.digits.items.len > 0 and other.digits.items.ptr == s.digits.items.ptr) {
            if (negative) {
                s.digits.clearRetainingCapacity();
            } else {
                if (s.digits.getLast().exp == math.maxInt(i64)) return error.Overflow;
                for (s.digits.items) |*d| d.exp += 1;
            }
            return;
        }
        for (other.digits.items) |d| try s.unit(a, d.exp, if (negative) -d.sign else d.sign);
    }
    /// Add ±other·2^offset directly without copying its mantissa.
    pub fn appendShifted(s: *Sum, a: A, other: Sum, offset: i128, negative: bool) !void {
        if (offset == 0) return s.append(a, other, negative);
        if (s.digits.items.len > 0 and other.digits.items.ptr == s.digits.items.ptr) {
            var copy = try other.shifted(a, offset, negative);
            defer copy.deinit(a);
            return s.append(a, copy, false);
        }
        try other.checkShift(offset);
        for (other.digits.items) |d| {
            try s.unit(a, @intCast(@as(i128, d.exp) + offset), if (negative) -d.sign else d.sign);
        }
    }
    fn checkShift(s: Sum, offset: i128) !void {
        const lo = s.valuation() orelse return;
        const hi = s.digits.getLast().exp;
        if (offset < @as(i128, math.minInt(i64)) - lo or offset > @as(i128, math.maxInt(i64)) - hi)
            return error.Overflow;
    }
    pub fn fromAtom(a: A, x: Atom) !Sum {
        var out = Sum{};
        errdefer out.deinit(a);
        try out.add(a, x, false);
        return out;
    }
    /// Expand an integer of any Zig integer type. Each bit is at its
    /// original position, so even the most negative integer is accepted.
    pub fn fromInt(a: A, value: anytype) !Sum {
        if (@typeInfo(@TypeOf(value)) != .int) @compileError("expected a typed integer");
        var out = Sum{};
        errdefer out.deinit(a);
        var n = @abs(value);
        while (n != 0) {
            try out.digits.append(a, .{ .exp = @ctz(n), .sign = if (value < 0) -1 else 1 });
            n &= n - 1;
        }
        return out;
    }

    /// Non-adjacent form. The result has no two neighboring occupied
    /// positions. This compresses long runs of ones without expanding gaps.
    pub fn canonical(s: Sum, a: A) !Sum {
        var out = Sum{};
        errdefer out.deinit(a);
        const items = s.digits.items;
        var i: usize = 0;
        var carry: i8 = 0;
        var e: i64 = 0;
        while (i < items.len or carry != 0) {
            if (carry == 0) e = items[i].exp;
            var v = carry;
            if (i < items.len and items[i].exp == e) {
                v += items[i].sign;
                i += 1;
            }
            const next = i < items.len and @as(i128, items[i].exp) == @as(i128, e) + 1;
            const d: i8 = if (@abs(v) != 1) 0 else if (next) -v else v;
            if (d != 0) try out.digits.append(a, .{ .exp = e, .sign = d });
            carry = @divExact(v - d, 2);
            if (carry != 0) e = try math.add(i64, e, 1);
        }
        return out;
    }
    pub fn clone(s: Sum, a: A) !Sum {
        return .{ .digits = try s.digits.clone(a) };
    }
    /// Highest binary position in the *magnitude*. Adjacent opposite
    /// digits can cancel many leading positions even in a normalized list.
    pub fn logFloor(s: Sum) ?i64 {
        const last = s.digits.getLastOrNull() orelse return null;
        var top = last.exp;
        var i = s.digits.items.len - 1;
        while (i != 0) {
            i -= 1;
            const d = s.digits.items[i];
            if (d.sign == last.sign) break;
            top -= 1;
            if (d.exp != top) break;
        }
        return top;
    }
    /// The lowest occupied position (undefined at zero).
    pub fn valuation(s: Sum) ?i64 {
        return if (s.digits.items.len == 0) null else s.digits.items[0].exp;
    }
    pub fn height(s: Sum) u64 {
        const e = s.valuation() orelse return 0;
        const top = s.logFloor().?;
        const den: u64 = if (e < 0) @abs(e) else 0;
        const mag: u64 = if (top < 0) 0 else @as(u64, @intCast(top)) + @intFromBool(top != e);
        return @max(den, mag);
    }
    /// Convert back only if the normalized odd mantissa and exponent fit.
    pub fn toDyadic(s: Sum) !@import("algebra.zig").Dyadic {
        const e = s.valuation() orelse return .zero;
        if (@as(i128, s.logFloor().?) - e >= 127) return error.Overflow;
        var bits: u128 = 0;
        for (s.digits.items) |d| {
            const gap = @as(i128, d.exp) - e;
            if (gap >= 128) break;
            const bit = @as(u128, 1) << @intCast(gap);
            if (d.sign < 0) bits -%= bit else bits +%= bit;
        }
        return .{ .m = @bitCast(bits), .exp = math.cast(i32, e) orelse return error.Overflow };
    }
    /// Return an independent sum multiplied by ±2^offset.
    pub fn shifted(s: Sum, a: A, offset: i128, negative: bool) !Sum {
        var out = try s.clone(a);
        errdefer out.deinit(a);
        for (out.digits.items) |*d| {
            d.exp = math.cast(i64, try math.add(i128, d.exp, offset)) orelse return error.Overflow;
            if (negative) d.sign = -d.sign;
        }
        return out;
    }
    /// Sparse convolution, with cancellation and carrying after each product.
    pub fn mul(s: Sum, a: A, t: Sum) !Sum {
        var result = Sum{};
        errdefer result.deinit(a);
        for (s.digits.items) |u| for (t.digits.items) |v| {
            try result.unit(a, try math.add(i64, u.exp, v.exp), u.sign * v.sign);
        };
        return result;
    }
    pub fn pow(s: Sum, a: A, exponent: usize) !Sum {
        var result = try Sum.fromAtom(a, .{ .m = 1, .exp = 0 });
        errdefer result.deinit(a);
        if (exponent == 0) return result;
        var x = try s.clone(a);
        defer x.deinit(a);
        var n = exponent;
        while (true) {
            if (n & 1 != 0) {
                const product = try result.mul(a, x);
                result.deinit(a);
                result = product;
            }
            n >>= 1;
            if (n == 0) break;
            const square = try x.mul(a, x);
            x.deinit(a);
            x = square;
        }
        return result;
    }
    /// Exact dyadic division. A non-dyadic quotient leaves an odd factor
    /// in the denominator. The work cap counts output bits of long division.
    pub fn divExact(s: Sum, a: A, t: Sum, max_steps: usize) !Sum {
        const te = t.valuation() orelse return error.DivisionByZero;
        const se = s.valuation() orelse return .{};
        const min_exp = try math.sub(i64, se, te);
        if (t.digits.items.len == 1) {
            if (max_steps == 0) return error.OperationBudgetExceeded;
            return s.shifted(a, -@as(i128, te), t.signum() < 0);
        }
        const top = t.logFloor().?;
        var rem = try s.shifted(a, 0, s.signum() < 0);
        defer rem.deinit(a);
        var q = Sum{};
        errdefer q.deinit(a);
        var steps: usize = 0;
        while (rem.logFloor()) |hi| {
            var shift = try math.sub(i64, hi, top);
            if (shift < min_exp) return error.NonExactDivision;
            if (steps == max_steps) return error.OperationBudgetExceeded;
            steps += 1;
            while (true) {
                var next = try rem.clone(a);
                errdefer next.deinit(a);
                for (t.digits.items) |d| {
                    try next.unit(a, try math.add(i64, d.exp, shift), -d.sign * t.signum());
                }
                if (next.signum() >= 0) {
                    try q.unit(a, shift, s.signum() * t.signum());
                    rem.deinit(a);
                    rem = next;
                    break;
                }
                if (shift == min_exp) return error.NonExactDivision;
                next.deinit(a);
                shift -= 1;
            }
        }
        return q;
    }
    /// Representative modulo 2^k Z with absolute value at most half the
    /// spacing. Both choices at a tie are equally accurate.
    pub fn residue(s: Sum, a: A, k: i64) !Sum {
        if (k < 0) return error.InvalidPrecision;
        return s.centered(a, k);
    }
    /// Nearest-grid remainder, also for fractional grids with negative k.
    pub fn centered(s: Sum, a: A, k: i64) !Sum {
        var i: usize = 0;
        while (i < s.digits.items.len and s.digits.items[i].exp < k) i += 1;
        var out = Sum{};
        errdefer out.deinit(a);
        try out.digits.appendSlice(a, s.digits.items[0..i]);
        if (out.logFloor()) |e| {
            if (e == k - 1 and out.valuation().? < e)
                try out.unit(a, k, -out.signum());
        }
        return out;
    }
    /// Existence of a multiple of 2^k within absolute distance 2^(-k).
    pub fn nearZero(s: Sum, a: A, k: i64) !bool {
        var r = try s.residue(a, k);
        defer r.deinit(a);
        return r.small(a, k);
    }
    pub fn signum(s: Sum) i8 {
        return if (s.digits.getLastOrNull()) |v| v.sign else 0;
    }
    pub fn divisible(s: Sum, level: i64) bool {
        return s.digits.items.len == 0 or s.digits.items[0].exp >= level;
    }
    pub fn small(s: Sum, a: A, level: i64) !bool {
        if (level < 0) return error.InvalidPrecision;
        return s.atMostPower(a, -level);
    }
    /// Exact comparison |s| ≤ 2^exponent for any signed exponent.
    pub fn atMostPower(s: Sum, a: A, exponent: i64) !bool {
        var delta = Sum{};
        defer delta.deinit(a);
        try delta.append(a, s, s.signum() < 0);
        try delta.unit(a, exponent, -1);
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

test "trillion-bit gaps, cancellation, wide products, exact and nonexact division" {
    const a = std.testing.allocator;
    const t = std.testing;
    var x = try Sum.fromAtom(a, .{ .m = 1, .exp = 1_000_000_000_000 });
    defer x.deinit(a);
    try x.add(a, .{ .m = -1, .exp = 0 }, false);
    try t.expectEqual(999_999_999_999, x.logFloor().?);
    try t.expectEqual(1_000_000_000_000, x.height());
    try t.expectError(error.Overflow, x.toDyadic());
    var y = try Sum.fromAtom(a, .{ .m = -3, .exp = -50 });
    defer y.deinit(a);
    var product = try x.mul(a, y);
    defer product.deinit(a);
    var recovered = try product.divExact(a, x, 2);
    defer recovered.deinit(a);
    try t.expect(try y.eql(a, recovered));
    try t.expectError(error.OperationBudgetExceeded, product.divExact(a, y, 3));
    var p = try y.pow(a, 201);
    defer p.deinit(a);
    var q = try y.pow(a, 199);
    defer q.deinit(a);
    var ratio = try p.divExact(a, q, 2);
    defer ratio.deinit(a);
    const d = try ratio.toDyadic();
    try t.expect(d.m == 9 and d.exp == -100);
    try ratio.append(a, ratio, true);
    try t.expectError(error.DivisionByZero, x.divExact(a, ratio, 1));
    try ratio.add(a, .{ .m = 1, .exp = -52 }, false);
    try t.expectError(error.NonExactDivision, ratio.divExact(a, y, 4));
    try ratio.append(a, ratio, false);
    try t.expectEqual(-51, ratio.valuation().?);
}

test "signed sparse bit arithmetic agrees with dense integer arithmetic on short intervals" {
    const a = std.testing.allocator;
    const t = std.testing;
    var prng = std.Random.DefaultPrng.init(0xa755);
    for (0..300) |_| {
        var s = Sum{};
        defer s.deinit(a);
        var num: i64 = 0;
        for (0..16) |_| {
            const m = prng.random().int(i16);
            const e = prng.random().int(u5);
            try s.add(a, .{ .m = m, .exp = @as(i64, e) - 16 }, false);
            num += @as(i64, m) << e;
        }
        const d = try @import("algebra.zig").Dyadic.init(num, -16);
        try t.expect((try s.toDyadic()).eql(d));
        try t.expectEqual(d.height(), s.height());
        var sparse = try s.canonical(a);
        defer sparse.deinit(a);
        try t.expect(try s.eql(a, sparse));
        for (sparse.digits.items, 0..) |digit, i| {
            if (i != 0) try t.expect(sparse.digits.items[i - 1].exp + 1 < digit.exp);
        }
        if (num != 0) try t.expectEqual(@as(i64, std.math.log2_int(u64, @abs(num))) - 16, s.logFloor().?);
        var b = try Sum.fromAtom(a, .{ .m = prng.random().int(i8) | 1, .exp = -31 });
        defer b.deinit(a);
        var p = try b.mul(a, s);
        defer p.deinit(a);
        var q = try p.divExact(a, b, 64);
        defer q.deinit(a);
        try t.expect(try s.eql(a, q));
        const k = prng.random().int(u4);
        const modulus = @as(i64, 1) << (@as(u6, k) + 16);
        const r = @mod(num, modulus);
        var red = try s.residue(a, k);
        defer red.deinit(a);
        const reduced = try red.toDyadic();
        const want = @min(r, modulus - r);
        try t.expect(@abs(reduced.toFloat()) == @as(f64, @floatFromInt(want)) / 65536);
        try t.expectEqual(want <= (@as(i64, 1) << (16 - @as(u6, k))), try s.nearZero(a, k));
    }
}

/// Owned output of a wide contraction. Inputs are always borrowed.
pub const Tensor = struct {
    allocator: A,
    dims: []const usize,
    data: []Sum,

    pub fn init(a: A, dims: []const usize) !Tensor {
        const count = try @import("layout.zig").size(dims);
        const ds = try a.dupe(usize, dims);
        errdefer a.free(ds);
        const data = try a.alloc(Sum, count);
        @memset(data, .{});
        return .{ .allocator = a, .dims = ds, .data = data };
    }
    pub fn deinit(t: *Tensor) void {
        for (t.data) |*v| v.deinit(t.allocator);
        t.allocator.free(t.data);
        t.allocator.free(t.dims);
        t.* = undefined;
    }
    pub fn validate(t: Tensor) !void {
        if (try @import("layout.zig").size(t.dims) != t.data.len) return error.InvalidShape;
        for (t.data) |x| try x.validate();
    }
    pub fn clone(t: Tensor, a: A) !Tensor {
        try t.validate();
        var out = try Tensor.init(a, t.dims);
        errdefer out.deinit();
        for (t.data, out.data) |x, *dst| dst.* = try x.clone(a);
        return out;
    }
    /// Scale every entry by 2^offset. Overflow leaves the tensor unchanged.
    pub fn shiftInPlace(t: Tensor, offset: i128) !void {
        for (t.data) |x| try x.checkShift(offset);
        for (t.data) |x| {
            for (x.digits.items) |*d| d.exp = @intCast(@as(i128, d.exp) + offset);
        }
    }
    pub fn get(t: Tensor, coords: []const usize) !*const Sum {
        return &t.data[try @import("layout.zig").encode(t.dims, coords)];
    }
    pub fn eql(t: Tensor, u: Tensor) !bool {
        if (!std.mem.eql(usize, t.dims, u.dims)) return false;
        for (t.data, u.data) |x, y| if (!try x.eql(t.allocator, y)) return false;
        return true;
    }
};
test "non-adjacent form, extreme exponent shift and signed 512-bit input" {
    const a = std.testing.allocator;
    var x = try Sum.fromInt(a, @as(i512, math.minInt(i512) + 1));
    defer x.deinit(a);
    var f = try x.canonical(a);
    defer f.deinit(a);
    try std.testing.expectEqual(2, f.digits.items.len);
    try std.testing.expectEqual(511, f.logFloor().? + 1);
    try std.testing.expect(try x.eql(a, f));
    var d = try Sum.fromAtom(a, .{ .m = 1, .exp = math.minInt(i64) });
    defer d.deinit(a);
    var one = try d.divExact(a, d, 1);
    defer one.deinit(a);
    try std.testing.expectEqual(0, one.valuation().?);
}

test "unsigned integer and an unrepresentable carry at the exponent limit" {
    const a = std.testing.allocator;
    var s = try Sum.fromInt(a, @as(u256, math.maxInt(u256)));
    defer s.deinit(a);
    try s.add(a, .{ .m = 1, .exp = 0 }, false);
    try std.testing.expectEqual(256, s.valuation().?);
    var limit = try Sum.fromAtom(a, .{ .m = -1, .exp = math.maxInt(i64) });
    defer limit.deinit(a);
    try std.testing.expectError(error.Overflow, limit.add(a, .{ .m = -1, .exp = math.maxInt(i64) }, false));
    try std.testing.expectEqual(-1, limit.signum());
}

test "shifted aliases, sparse fractional remainder and atomic tensor scaling" {
    const a = std.testing.allocator;
    var data = try Tensor.init(a, &.{2});
    defer data.deinit();
    const x = &data.data[0];
    try x.add(a, .{ .m = 1, .exp = -1_000_000_000_000 }, false);
    try x.appendShifted(a, x.*, 1_000_000_000_000, true);
    var r = try x.centered(a, -300);
    defer r.deinit(a);
    try std.testing.expectEqual(1, r.signum());
    try std.testing.expectEqual(-1_000_000_000_000, r.logFloor().?);
    try data.data[1].add(a, .{ .m = 1, .exp = math.maxInt(i64) }, false);
    try std.testing.expectError(error.Overflow, data.shiftInPlace(1));
    try std.testing.expectEqual(-1_000_000_000_000, x.valuation().?);
    try data.shiftInPlace(-2);
    try std.testing.expectEqual(-2, x.logFloor().? + 1);
}
