//! Real part, signed digit substitution and truncation in Lemma 16.2.
//! Gaussian rational arithmetic keeps conjugate pairs exact.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const alg = @import("algebra.zig");
const Q = alg.Rational;
const D = alg.Dyadic;
const Tensor = @import("tensor.zig").Tensor;
const Family = @import("polynomial.zig").Family;
const Planes = @import("modular.zig").Planes;
pub const Gaussian = @import("number_field.zig").NumberField(&.{ 1, 0 });
const G = Gaussian;
const Digits = Family(G, 1);
pub const Laurent = Family(i128, 1);

/// Return the common-radix Laurent tensor for Re Φ. A coefficient
/// c * Φ may be supplied by using c as a further variable of Φ.
pub fn substitute(comptime n: usize, a: Allocator, phi: Family(i128, n), params: [n]G, bits: u7) !Laurent {
    return digitSubstitution(i128, n, a, phi, params, bits);
}

fn digitSubstitution(comptime K: type, comptime n: usize, a: Allocator, phi: Family(i128, n), params: [n]G, bits: u7) !Family(K, 1) {
    var digits: [n]Digits = undefined;
    var used: usize = 0;
    defer for (digits[0..used]) |*f| f.deinit();
    for (params, &digits) |z, *f| {
        var planes = try Planes.init(a, &.{ try z.coeff[0].roundBinary(bits), try z.coeff[1].roundBinary(bits) });
        defer planes.deinit();
        f.* = try Digits.init(a, &.{});
        used += 1;
        for (planes.exponents, 0..) |e, j| {
            const v = planes.plane(j);
            try f.addValues(.{e}, &.{.{ .coeff = .{ Q.int(v[0]), Q.int(v[1]) } }});
        }
    }
    var out = try Family(K, 1).init(a, phi.dims);
    errdefer out.deinit();
    for (phi.terms.items) |term| {
        var p = try Digits.init(a, &.{});
        defer p.deinit();
        try p.addValues(.{0}, &.{G.one});
        for (term.exp, &digits) |k, *z| {
            if (k < 0) return error.NegativeDegree;
            if (k == 0) continue;
            var power = try z.power(a, @intCast(k));
            defer power.deinit();
            const next = try p.product(a, power);
            p.deinit();
            p = next;
        }
        for (p.terms.items) |t| {
            const v = t.value.data[0];
            if (v.coeff[0].den != 1 or v.coeff[1].den != 1) return error.NonIntegral;
            if (K == i128) {
                if (v.coeff[0].num == 0) continue;
                var c = try term.value.scale(a, v.coeff[0].num);
                defer c.deinit();
                try out.addTerm(t.exp, c);
            } else {
                var c = try Tensor(G).init(a, phi.dims);
                defer c.deinit();
                for (c.data, term.value.data) |*z, scalar| z.* = try v.scale(Q.int(scalar));
                try out.addTerm(t.exp, c);
            }
        }
    }
    return out;
}

pub const Truncation = struct {
    value: Tensor(D),
    tail: Tensor(D),
    /// Exact Frobenius tail bound is tail_l1_max * 2^(-bits).
    tail_l1_max: u256,
    bits: u31,
    /// A floating upper bound rounded outwards, including subnormals.
    tail_upper: f64,
    pub fn deinit(self: *Truncation) void {
        self.value.deinit();
        self.tail.deinit();
        self.* = undefined;
    }
};
pub fn truncate(a: Allocator, w: Laurent, b: u31) !Truncation {
    var z = try Tensor(D).init(a, w.dims);
    errdefer z.deinit();
    var tail = try Tensor(D).init(a, w.dims);
    errdefer tail.deinit();
    const cutoff = -@as(i32, b);
    var max: u256 = 0;
    for (w.terms.items) |t| {
        const e = t.exp[0];
        const out = if (e < cutoff) tail else z;
        if (e < cutoff) {
            var sum: u256 = 0;
            for (t.value.data) |v| sum += @abs(v);
            max = @max(max, sum);
        }
        for (t.value.data, out.data) |v, *dst| dst.* = try dst.add(try D.init(v, e));
    }
    // One integer coefficient tensor per exponent. Sum the geometric series.
    // Round the coefficient upwards before converting it to binary64.
    // A 53-bit integer, or the carry 2^53, converts exactly.
    const shift = if (max == 0) 0 else math.log2_int(u256, max) -| 52;
    const up: u64 = @intCast((max >> shift) + @intFromBool((max >> shift) << shift != max));
    const coefficient: f64 = @floatFromInt(up);
    const bound = if (max == 0) 0 else math.nextAfter(f64, math.ldexp(coefficient, @max(cutoff + shift, -2048)), math.inf(f64));
    return .{ .value = z, .tail = tail, .tail_l1_max = max, .bits = b, .tail_upper = bound };
}

/// One set of nonzero samples and scalar weights for the entire tensor.
/// The functional is checked on each support monomial, so mutation or
/// reuse on a different Laurent family cannot silently change its meaning.
pub const Recovery = struct {
    const F = Family(Q, 1);
    allocator: Allocator,
    points: []Q,
    weights: []Q,

    pub fn deinit(self: *Recovery) void {
        self.allocator.free(self.points);
        self.allocator.free(self.weights);
        self.* = undefined;
    }

    fn functional(exp: F.Exponent, b: u31) !Q {
        if (exp[0] < -@as(i32, b)) return Q.zero;
        return F.monomial(exp, .{Q.int(2)});
    }

    /// Positive integer nodes 1,...,m give a generalized Vandermonde
    /// system with distinct exponents. m is the actual support size.
    pub fn init(a: Allocator, w: Laurent, b: u31) !Recovery {
        const points = try a.alloc(Q, w.terms.items.len);
        defer a.free(points);
        for (points, 1..) |*x, j| x.* = Q.int(@intCast(j));
        return at(a, w, b, points);
    }

    pub fn at(a: Allocator, w: Laurent, b: u31, points: []const Q) !Recovery {
        const m = points.len;
        if (m != w.terms.items.len) return error.InvalidShape;
        const exps = try a.alloc(F.Exponent, m);
        defer a.free(exps);
        const xs = try a.alloc(F.Point, m);
        defer a.free(xs);
        const values = try a.alloc(Q, m);
        defer a.free(values);
        for (points, w.terms.items, xs, exps, values) |x, t, *pt, *e, *v| {
            if (x.num == 0) return error.InvalidPoint;
            pt.* = .{x};
            e.* = t.exp;
            v.* = try functional(t.exp, b);
        }
        const weights = if (m == 0) try a.alloc(Q, 0) else try F.weights(a, xs, exps, values);
        errdefer a.free(weights);
        return .{ .allocator = a, .points = try a.dupe(Q, points), .weights = weights };
    }

    pub fn verify(self: Recovery, w: Laurent, b: u31) !void {
        if (self.points.len != self.weights.len or self.points.len != w.terms.items.len) return error.InvalidShape;
        for (w.terms.items) |t| {
            var sum = Q.zero;
            for (self.points, self.weights) |x, c| {
                if (x.num == 0) return error.InvalidPoint;
                sum = try sum.add(try c.mul(try F.monomial(t.exp, .{x})));
            }
            if (!sum.eql(try functional(t.exp, b))) return error.InvalidRecovery;
        }
    }

    pub fn apply(self: Recovery, a: Allocator, w: Laurent, b: u31) !Tensor(Q) {
        try self.verify(w, b);
        var z = try Tensor(Q).init(a, w.dims);
        errdefer z.deinit();
        for (self.weights, self.points) |weight, x| {
            for (w.terms.items) |t| {
                const scalar = try weight.mul(try F.monomial(t.exp, .{x}));
                for (t.value.data, z.data) |v, *dst| dst.* = try dst.add(try Q.int(v).mul(scalar));
            }
        }
        return z;
    }
};

/// Recover Z₀ as a combination of Laurent evaluations at caller-supplied
/// nonzero rational points. To choose nodes automatically, use Recovery.init.
pub fn recover(a: Allocator, w: Laurent, b: u31, points: []const Q) !Tensor(Q) {
    var plan = try Recovery.at(a, w, b, points);
    defer plan.deinit();
    return plan.apply(a, w, b);
}

test "complex conjugate pair, small tail and recovery by nonzero rational evaluations" {
    const a = std.testing.allocator;
    var p = try Family(i128, 1).init(a, &.{2});
    defer p.deinit();
    try p.addValues(.{2}, &.{ 1, 2 });
    try p.addValues(.{1}, &.{ -1, 0 });
    const z: G = .{ .coeff = .{ try Q.init(-5, 4), try Q.init(3, 8) } };
    var w = try substitute(1, a, p, .{z}, 3);
    defer w.deinit();
    var result = try truncate(a, w, 3);
    defer result.deinit();
    try std.testing.expect((try result.tail.norm()) <= result.tail_upper);
    try std.testing.expect((try result.tail.norm()) > 0);
    const expected = [_]Q{ try Q.init(171, 64), try Q.init(91, 32) };
    const points = try a.alloc(Q, w.terms.items.len);
    defer a.free(points);
    for (points, 1..) |*v, i| v.* = Q.int(@intCast(i));
    var from_values = try recover(a, w, 3, points);
    defer from_values.deinit();
    for (result.value.data, result.tail.data, expected, from_values.data) |v, t, c, l| {
        try std.testing.expect(v.multiple(-3));
        try std.testing.expectEqual(c, try (try v.add(t)).toRational());
        try std.testing.expectEqual(l, try v.toRational());
    }
}

test "ties to even are retained after digit substitution" {
    const a = std.testing.allocator;
    var p = try Family(i128, 2).init(a, &.{1});
    defer p.deinit();
    try p.addValues(.{ 1, 1 }, &.{1});
    var w = try substitute(2, a, p, .{ G.rational(try Q.init(5, 8)), G.rational(try Q.init(7, 8)) }, 2);
    defer w.deinit();
    var result = try truncate(a, w, 4);
    defer result.deinit();
    try std.testing.expectEqual(D.pow2(-1), result.value.data[0]);
}

test "support-sensitive Laurent recovery, tampered weights and tiny nonzero tails" {
    const a = std.testing.allocator;
    var p = try Laurent.init(a, &.{1});
    defer p.deinit();
    var empty = try Recovery.init(a, p, 5);
    defer empty.deinit();
    try empty.verify(p, 5);
    try p.addValues(.{-7}, &.{-3});
    try p.addValues(.{-2}, &.{5});
    try p.addValues(.{1}, &.{3});
    var rec = try Recovery.init(a, p, 5);
    defer rec.deinit();
    var z = try rec.apply(a, p, 5);
    defer z.deinit();
    try std.testing.expectEqual(try Q.init(29, 4), z.data[0]);
    try std.testing.expectError(error.InvalidRecovery, rec.verify(p, 8));
    rec.weights[0] = try rec.weights[0].add(Q.one);
    try std.testing.expectError(error.InvalidRecovery, rec.verify(p, 5));
    var tiny = try Laurent.init(a, &.{1});
    defer tiny.deinit();
    try tiny.addValues(.{-1000001}, &.{-7});
    var result = try truncate(a, tiny, 1000000);
    defer result.deinit();
    try std.testing.expect(result.tail_upper > 0);
    try std.testing.expectEqual(7, result.tail_l1_max);
    try std.testing.expectEqual(try D.init(-7, -1000001), result.tail.data[0]);
}

/// A finite instance of the product sum in Lemma 16.2. Use unused
/// parameters to pad factors with fewer variables. All inputs are borrowed.
pub fn Products(comptime n: usize) type {
    const Poly = Family(i128, n);
    const TG = Tensor(G);
    return struct {
        const Self = @This();
        pub const Factor = struct { phi: Poly, assignment: [n]G };
        pub const Term = struct { scalar: G, factors: []const Factor };
        terms: []const Term,

        pub const Shortened = struct {
            /// Original sum before any rounding, including its imaginary part.
            original: TG,
            /// The common-radix polynomial for the real part of the sum.
            laurent: Laurent,
            truncation: Truncation,

            pub fn deinit(s: *Shortened) void {
                s.original.deinit();
                s.laurent.deinit();
                s.truncation.deinit();
                s.* = undefined;
            }

            /// The exact real error from rounding and discarding small digits.
            pub fn errorTensor(s: Shortened, a: Allocator) !Tensor(Q) {
                var out = try Tensor(Q).init(a, s.original.dims);
                errdefer out.deinit();
                for (out.data, s.original.data, s.truncation.value.data) |*e, v, z| e.* = try v.coeff[0].sub(try z.toRational());
                return out;
            }

            /// Check X and G entrywise, then return L in X=G+Z₀+L.
            /// Z₀ is the dyadic tensor in truncation.value.
            pub fn residual(s: Shortened, a: Allocator, x: Tensor(Q), g: Tensor(Q), q: u32) !Tensor(Q) {
                const trunc = s.truncation;
                if (!x.sameShape(g) or !std.mem.eql(usize, x.dims, trunc.value.dims)) return error.InvalidShape;
                var out = try Tensor(Q).init(a, x.dims);
                errdefer out.deinit();
                for (out.data, x.data, g.data, trunc.value.data) |*l, v, h, z| {
                    if (v.den != 1) return error.NonIntegral;
                    if (!h.multiple(2, q) or !z.multiple(-@as(i64, trunc.bits))) return error.NotDivisible;
                    l.* = try (try v.sub(h)).sub(try z.toRational());
                }
                return out;
            }
        };

        const Pair = struct {
            original: TG,
            digits: Digits,

            fn deinit(pair: *Pair) void {
                pair.original.deinit();
                pair.digits.deinit();
            }
        };

        fn product(a: Allocator, term: Term, dims: []const usize, bits: u7) !Pair {
            const units = try a.alloc(usize, dims.len);
            defer a.free(units);
            @memset(units, 1);
            var atom = try Family(i128, 1).init(a, units);
            defer atom.deinit();
            try atom.addValues(.{1}, &.{1});
            var digits = try digitSubstitution(G, 1, a, atom, .{term.scalar}, bits);
            errdefer digits.deinit();
            var value = try TG.fromSlice(a, units, &.{term.scalar});
            errdefer value.deinit();
            for (term.factors) |factor| {
                if (!std.mem.eql(usize, factor.phi.dims, dims)) return error.InvalidShape;
                var converted = try @import("polynomial.zig").fromIntegers(G, n, a, factor.phi);
                defer converted.deinit();
                var exact = try converted.evaluate(a, factor.assignment);
                defer exact.deinit();
                const next = try value.product(a, exact);
                value.deinit();
                value = next;
                var f = try digitSubstitution(G, n, a, factor.phi, factor.assignment, bits);
                defer f.deinit();
                const combined = try digits.product(a, f);
                digits.deinit();
                digits = combined;
            }
            return .{ .original = value, .digits = digits };
        }

        /// Round every parameter and multiplier. Take the real part after
        /// the products, so imaginary factors can contribute to it.
        pub fn shorten(s: Self, a: Allocator, bits: u7, b: u31) !Shortened {
            if (s.terms.len == 0) return error.EmptySum;
            const t = s.terms[0].factors.len;
            const dims = if (t == 0) &.{} else s.terms[0].factors[0].phi.dims;
            const shape = try a.alloc(usize, dims.len);
            defer a.free(shape);
            for (dims, shape) |d, *v| v.* = try math.powi(usize, d, t);
            var value = try TG.init(a, shape);
            errdefer value.deinit();
            var poly = try Laurent.init(a, shape);
            errdefer poly.deinit();
            var real = try Tensor(i128).init(a, shape);
            defer real.deinit();
            for (s.terms) |term| {
                if (term.factors.len != t) return error.InvalidPower;
                var pair = try product(a, term, dims, bits);
                defer pair.deinit();
                for (value.data, pair.original.data) |*dst, x| dst.* = try dst.add(x);
                for (pair.digits.terms.items) |u| {
                    for (real.data, u.value.data) |*dst, x| {
                        if (x.coeff[0].den != 1) return error.NonIntegral;
                        dst.* = x.coeff[0].num;
                    }
                    try poly.addTerm(u.exp, real);
                }
            }
            return .{ .original = value, .laurent = poly, .truncation = try truncate(a, poly, b) };
        }
    };
}

test "product sum uses all imaginary cross terms and one multiplier per product" {
    const a = std.testing.allocator;
    const S = Products(1);
    var p = try Family(i128, 1).init(a, &.{2});
    defer p.deinit();
    try p.addValues(.{0}, &.{ 0, 1 });
    try p.addValues(.{1}, &.{ 1, 0 });
    const i = G.generator;
    const u = G.rational(try Q.init(1, 3));
    const fi = S.Factor{ .phi = p, .assignment = .{i} };
    const fu = S.Factor{ .phi = p, .assignment = .{u} };
    const data = S{ .terms = &.{ .{ .scalar = G.one, .factors = &.{ fi, fi } }, .{ .scalar = i, .factors = &.{ fi, fu } } } };
    var h = try data.shorten(a, 2, 1);
    defer h.deinit();
    try std.testing.expectEqualSlices(G, &.{
        try G.int(-1).sub(u), try i.sub(G.one), try i.add(try i.mul(u)), try G.one.add(i),
    }, h.original.data);
    var errors = try h.errorTensor(a);
    defer errors.deinit();
    try std.testing.expectEqualSlices(Q, &.{ try Q.init(-1, 3), Q.zero, Q.zero, Q.zero }, errors.data);
    try std.testing.expectEqual(try D.init(-1, -2), h.truncation.tail.data[0]);
    var plan = try Recovery.init(a, h.laurent, 1);
    defer plan.deinit();
    var z = try plan.apply(a, h.laurent, 1);
    defer z.deinit();
    try std.testing.expectEqualSlices(Q, &.{ Q.int(-1), Q.int(-1), Q.zero, Q.one }, z.data);
    var g = try Tensor(Q).init(a, z.dims);
    defer g.deinit();
    var l = try h.residual(a, z, g, 2);
    defer l.deinit();
    try std.testing.expectEqual(0, l.supportSize());
    g.data[0] = Q.int(2);
    try std.testing.expectError(error.NotDivisible, h.residual(a, z, g, 2));
    const mixed = S{ .terms = &.{ data.terms[0], .{ .scalar = G.one, .factors = &.{fi} } } };
    try std.testing.expectError(error.InvalidPower, mixed.shorten(a, 2, 1));
}

test "empty tensor products still round the scalar" {
    const a = std.testing.allocator;
    const S = Products(0);
    const data = S{ .terms = &.{.{ .scalar = G.rational(try Q.init(3, 8)), .factors = &.{} }} };
    var h = try data.shorten(a, 2, 1);
    defer h.deinit();
    try std.testing.expectEqual(D.pow2(-1), h.truncation.value.data[0]);
    try std.testing.expectError(error.EmptySum, (S{ .terms = &.{} }).shorten(a, 2, 1));
}
