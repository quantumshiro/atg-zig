//! Scalar arithmetic used by matrices, tensor contractions and certificates.
//! The bounded exact types return errors when a result cannot be represented.
const std = @import("std");
const math = std.math;
pub const Complex = math.Complex(f64);
pub const Error = error{ Overflow, DivisionByZero, NonExactDivision, NonFinite, NotDyadic };

fn gcd(a0: u256, b0: u256) u256 {
    var a = a0;
    var b = b0;
    while (b != 0) {
        const r = a % b;
        a = b;
        b = r;
    }
    return a;
}

/// Reduced fraction with positive denominator. Construct with init or int.
/// Intermediate products and sums use twice the stored bit width.
pub const Rational = struct {
    num: i128,
    den: i128,

    pub const zero = int(0);
    pub const one = int(1);

    pub fn int(n: i128) Rational {
        return .{ .num = n, .den = 1 };
    }

    pub fn init(n: i128, d: i128) Error!Rational {
        return normalized(n, d);
    }

    fn normalized(n: i256, d: i256) Error!Rational {
        if (d == 0) return error.DivisionByZero;
        if (n == 0) return zero;
        const g: i256 = @intCast(gcd(@abs(n), @abs(d)));
        const signed = if (d < 0) -g else g;
        return .{
            .num = math.cast(i128, @divTrunc(n, signed)) orelse return error.Overflow,
            .den = math.cast(i128, @divTrunc(d, signed)) orelse return error.Overflow,
        };
    }

    pub fn add(a: Rational, b: Rational) Error!Rational {
        return normalized(@as(i256, a.num) * b.den + @as(i256, b.num) * a.den, @as(i256, a.den) * b.den);
    }

    pub fn sub(a: Rational, b: Rational) Error!Rational {
        return normalized(@as(i256, a.num) * b.den - @as(i256, b.num) * a.den, @as(i256, a.den) * b.den);
    }

    pub fn mul(a: Rational, b: Rational) Error!Rational {
        return normalized(@as(i256, a.num) * b.num, @as(i256, a.den) * b.den);
    }

    pub fn div(a: Rational, b: Rational) Error!Rational {
        return normalized(@as(i256, a.num) * b.den, @as(i256, a.den) * b.num);
    }

    pub fn neg(a: Rational) Error!Rational {
        return .{ .num = try math.negate(a.num), .den = a.den };
    }

    pub fn eql(a: Rational, b: Rational) bool {
        return a.num == b.num and a.den == b.den;
    }

    pub fn order(a: Rational, b: Rational) math.Order {
        return math.order(@as(i256, a.num) * b.den, @as(i256, b.num) * a.den);
    }

    pub fn toFloat(a: Rational) f64 {
        return @as(f64, @floatFromInt(a.num)) / @as(f64, @floatFromInt(a.den));
    }

    pub fn toDyadic(a: Rational) Error!Dyadic {
        if (a.den & (a.den - 1) != 0) return error.NotDyadic;
        return Dyadic.init(a.num, -@as(i32, @ctz(a.den)));
    }

    /// Round to a multiple of 2^(-bits). Exact ties go to the even integer.
    pub fn roundBinary(a: Rational, bits: u7) Error!Dyadic {
        const n = @as(i256, a.num) << bits;
        const q = @divFloor(n, a.den);
        const r2 = 2 * @mod(n, a.den);
        const rounded = q + @as(i256, @intFromBool(r2 > a.den or (r2 == a.den and q & 1 != 0)));
        return Dyadic.normalize(rounded, -@as(i64, bits));
    }

    /// Membership in D^e Z, valid also for negative e and non-prime D.
    pub fn multiple(a: Rational, radix: u32, e: i64) bool {
        if (radix < 2) return false;
        if (a.num == 0) return true;
        if (e >= 0) {
            if (a.den != 1) return false;
            var n = @abs(a.num);
            var i: i64 = 0;
            while (i < e) : (i += 1) {
                if (n % radix != 0) return false;
                n /= radix;
            }
            return true;
        }
        var d: u128 = @intCast(a.den);
        var k = @abs(e);
        while (d != 1 and k > 0) : (k -= 1) {
            const g: u128 = @intCast(gcd(d, radix));
            if (g == 1) return false;
            d /= g;
        }
        return d == 1;
    }
};

/// m * 2^exp, with m odd or (m,exp) = (0,0). No allocation for large exponents.
pub const Dyadic = struct {
    m: i128,
    exp: i32,

    pub const zero: Dyadic = .{ .m = 0, .exp = 0 };
    pub const one: Dyadic = .{ .m = 1, .exp = 0 };

    pub fn init(m: i128, exp: i32) Error!Dyadic {
        return normalize(m, exp);
    }

    pub fn pow2(exp: i32) Dyadic {
        return .{ .m = 1, .exp = exp };
    }

    fn normalize(m: i256, exp: i64) Error!Dyadic {
        if (m == 0) return zero;
        const t: u8 = @intCast(@ctz(m));
        return .{
            .m = math.cast(i128, m >> t) orelse return error.Overflow,
            .exp = math.cast(i32, exp + t) orelse return error.Overflow,
        };
    }

    pub fn add(a: Dyadic, b: Dyadic) Error!Dyadic {
        return combine(a, b, false);
    }

    pub fn sub(a: Dyadic, b: Dyadic) Error!Dyadic {
        return combine(a, b, true);
    }

    fn combine(a: Dyadic, b: Dyadic, minus: bool) Error!Dyadic {
        if (b.m == 0) return a;
        if (a.m == 0) return if (minus) try b.neg() else b;
        const e: i64 = @min(a.exp, b.exp);
        // A gap of at least 128 cannot cancel into an odd signed 128-bit result.
        if (@as(i64, @max(a.exp, b.exp)) - e >= 128) return error.Overflow;
        const lhs = @as(i256, a.m) << @intCast(a.exp - e);
        const rhs = @as(i256, b.m) << @intCast(b.exp - e);
        return normalize(if (minus) lhs - rhs else lhs + rhs, e);
    }

    pub fn neg(a: Dyadic) Error!Dyadic {
        return .{ .m = try math.negate(a.m), .exp = a.exp };
    }

    pub fn mul(a: Dyadic, b: Dyadic) Error!Dyadic {
        return normalize(@as(i256, a.m) * b.m, @as(i64, a.exp) + b.exp);
    }

    pub fn div(a: Dyadic, b: Dyadic) Error!Dyadic {
        if (b.m == 0) return error.DivisionByZero;
        if (@rem(a.m, b.m) != 0) return error.NonExactDivision;
        return normalize(@divTrunc(a.m, b.m), @as(i64, a.exp) - b.exp);
    }

    pub fn eql(a: Dyadic, b: Dyadic) bool {
        return a.m == b.m and a.exp == b.exp;
    }

    pub fn multiple(a: Dyadic, e: i64) bool {
        return a.m == 0 or a.exp >= e;
    }

    pub fn denominatorBits(a: Dyadic) u32 {
        return if (a.exp < 0) @abs(a.exp) else 0;
    }

    pub fn logAbsCeil(a: Dyadic) ?i64 {
        if (a.m == 0) return null;
        return @as(i64, a.exp) + 128 - @as(i64, @clz(@abs(a.m) - 1));
    }

    /// Smallest nonnegative integral h bounding denominator and magnitude by 2^h.
    pub fn height(a: Dyadic) u32 {
        return @intCast(@max(@as(i64, a.denominatorBits()), a.logAbsCeil() orelse 0));
    }

    pub fn toFloat(a: Dyadic) f64 {
        return math.ldexp(@as(f64, @floatFromInt(a.m)), std.math.clamp(a.exp, -2048, 2048));
    }

    pub fn toRational(a: Dyadic) Error!Rational {
        if (a.exp > 127 or a.exp < -126) return error.Overflow;
        if (a.exp < 0) return .{ .num = a.m, .den = @as(i128, 1) << @intCast(-a.exp) };
        return Rational.int(math.cast(i128, @as(i256, a.m) << @intCast(a.exp)) orelse return error.Overflow);
    }
};

pub fn isPrime(n: u32) bool {
    if (n < 2 or n % 2 == 0) return n == 2;
    var d: u32 = 3;
    while (d <= n / d) : (d += 2) if (n % d == 0) return false;
    return true;
}

pub fn PrimeField(comptime modulus: u32) type {
    comptime {
        @setEvalBranchQuota(300_000);
        if (!isPrime(modulus)) @compileError("PrimeField needs a prime modulus");
    }
    return struct {
        const F = @This();
        pub const prime = modulus;
        pub const zero: F = .{ .v = 0 };
        pub const one: F = .{ .v = 1 };
        v: u32,

        pub fn int(n: i128) F {
            return .{ .v = @intCast(@mod(n, modulus)) };
        }
        pub fn eql(a: F, b: F) bool {
            return a.v == b.v;
        }
        pub fn add(a: F, b: F) Error!F {
            return int(@as(i128, a.v) + b.v);
        }
        pub fn sub(a: F, b: F) Error!F {
            return int(@as(i128, a.v) - b.v);
        }
        pub fn neg(a: F) Error!F {
            return int(-@as(i128, a.v));
        }
        pub fn mul(a: F, b: F) Error!F {
            return int(@as(i128, a.v) * b.v);
        }
        pub fn div(a: F, b: F) Error!F {
            if (b.v == 0) return error.DivisionByZero;
            return a.mul(try Ops(F).pow(b, modulus - 2));
        }
    };
}

/// Operations for signed integers, real or complex doubles, or a user-defined
/// commutative ring implementing the same checked operations as Rational.
pub fn Ops(comptime K: type) type {
    const integer = @typeInfo(K) == .int;
    const float = K == f64;
    const complex = K == Complex;
    return struct {
        pub const zero: K = if (integer or float) 0 else if (complex) .init(0, 0) else K.zero;
        pub const one: K = if (integer or float) 1 else if (complex) .init(1, 0) else K.one;
        pub const approximate = float or complex;
        pub fn fromInt(x: i128) Error!K {
            if (integer) return math.cast(K, x) orelse error.Overflow;
            if (float) return @floatFromInt(x);
            if (complex) return .init(@floatFromInt(x), 0);
            if (K == Dyadic) return Dyadic.init(x, 0);
            return K.int(x);
        }
        pub fn eql(a: K, b: K) bool {
            if (integer or float) return a == b;
            if (complex) return a.re == b.re and a.im == b.im;
            return a.eql(b);
        }
        pub fn check(x: K) Error!K {
            if (float and !math.isFinite(x)) return error.NonFinite;
            if (complex and (!math.isFinite(x.re) or !math.isFinite(x.im))) return error.NonFinite;
            return x;
        }
        pub fn add(a: K, b: K) Error!K {
            if (integer) return math.add(K, a, b);
            if (float) return check(a + b);
            if (complex) return check(a.add(b));
            return a.add(b);
        }
        pub fn sub(a: K, b: K) Error!K {
            if (integer) return math.sub(K, a, b);
            if (float) return check(a - b);
            if (complex) return check(a.sub(b));
            return a.sub(b);
        }
        pub fn neg(a: K) Error!K {
            if (integer) return math.negate(a);
            if (float) return check(-a);
            if (complex) return check(a.neg());
            return a.neg();
        }
        pub fn mul(a: K, b: K) Error!K {
            if (integer) return math.mul(K, a, b);
            if (float) return check(a * b);
            if (complex) return check(a.mul(b));
            return a.mul(b);
        }
        pub fn div(a: K, b: K) Error!K {
            if (eql(b, zero)) return error.DivisionByZero;
            if (integer) {
                if (@typeInfo(K).int.signedness == .signed and b == -1 and a == math.minInt(K)) return error.Overflow;
                if (@rem(a, b) != 0) return error.NonExactDivision;
                return @divTrunc(a, b);
            }
            if (float) return check(a / b);
            if (complex) {
                const scale = @max(@abs(b.re), @abs(b.im));
                const u = Complex.init(b.re / scale, b.im / scale);
                const v = Complex.init(a.re / scale, a.im / scale);
                return check(v.div(u));
            }
            return a.div(b);
        }
        pub fn pow(base: K, n: usize) Error!K {
            var x = base;
            var r = one;
            var e = n;
            while (e != 0) {
                if (e & 1 != 0) r = try mul(r, x);
                e >>= 1;
                if (e != 0) x = try mul(x, x);
            }
            return r;
        }
        pub fn conj(x: K) K {
            if (complex) return x.conjugate();
            if (!float and !integer and @hasDecl(K, "conjugate")) return x.conjugate();
            return x;
        }
        pub fn abs(x: K) f64 {
            if (integer) return @floatFromInt(@abs(x));
            if (float) return @abs(x);
            if (complex) return math.hypot(x.re, x.im);
            return @abs(x.toFloat());
        }
    };
}

test "bounded fractions reduce after wide intermediates and reject overflow" {
    const t = std.testing;
    const mx = math.maxInt(i128);
    const a = try Rational.init(mx, mx - 1);
    try t.expect((try a.div(a)).eql(.one));
    try t.expect((try (try a.add(a)).div(Rational.int(2))).eql(a));
    try t.expectError(error.Overflow, Rational.int(mx).add(.one));
    try t.expectError(error.DivisionByZero, Rational.init(1, 0));
    try t.expect((try Rational.init(-5, -15)).eql(try Rational.init(1, 3)));
    try t.expect((try Rational.init(1, 12)).multiple(6, -2));
    try t.expect(!(try Rational.init(1, 12)).multiple(6, -1));
    try t.expectError(error.NotDyadic, (try Rational.init(1, 3)).toDyadic());
    try t.expect((try (try Rational.init(-3, 4)).roundBinary(1)).eql(try Dyadic.init(-1, 0)));
    try t.expect((try (try Rational.init(5, 4)).roundBinary(1)).eql(.one));
}
test "dyadic normalization, signed divisibility and large precision" {
    const t = std.testing;
    const a = try Dyadic.init(12, -5);
    try t.expectEqual(@as(f64, 0.375), a.toFloat());
    try t.expect(a.multiple(-3) and !a.multiple(-2));
    try t.expectEqual(3, a.height());
    try t.expectEqual(5, (try Dyadic.init(-17, 0)).height());
    try t.expect((try a.mul(Dyadic.pow2(-10_000))).multiple(-10_003));
    try t.expect((try a.sub(a)).eql(.zero));
    try t.expectError(error.Overflow, a.add(.pow2(200)));
    try t.expectError(error.Overflow, Dyadic.pow2(math.maxInt(i32)).mul(.pow2(1)));
    try t.expect((try (try a.toRational()).toDyadic()).eql(a));
}
test "field and scalar operations" {
    const F = PrimeField(7);
    try std.testing.expectEqual(F.int(-2), try F.int(1).div(F.int(3)));
    try std.testing.expectError(error.DivisionByZero, F.one.div(F.zero));
    try std.testing.expectError(error.NonExactDivision, Ops(i64).div(2, 3));
    try std.testing.expectError(error.Overflow, Ops(i64).div(math.minInt(i64), -1));
    try std.testing.expectError(error.NonFinite, Ops(f64).mul(math.floatMax(f64), 2));
    try std.testing.expectEqual(Complex.init(0, 1), try Ops(Complex).div(.init(-1, 1), .init(1, 1)));
}
