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
    var out = try Laurent.init(a, phi.dims);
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
            const real = t.value.data[0].coeff[0];
            if (real.den != 1) return error.NonIntegral;
            if (real.num == 0) continue;
            var c = try term.value.scale(a, real.num);
            defer c.deinit();
            try out.addTerm(t.exp, c);
        }
    }
    return out;
}

pub const Truncation = struct {
    value: Tensor(D),
    tail: Tensor(D),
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
    var max: f64 = 0;
    for (w.terms.items) |t| {
        const e = t.exp[0];
        const out = if (e < cutoff) tail else z;
        if (e < cutoff) max = @max(max, try t.value.norm());
        for (t.value.data, out.data) |v, *dst| dst.* = try dst.add(try D.init(v, e));
    }
    // One integer coefficient tensor per exponent. Sum the geometric series.
    const bound = math.ldexp(max, @max(cutoff, -2048));
    return .{ .value = z, .tail = tail, .tail_upper = bound };
}

/// Recover Z₀ as a combination of full Laurent evaluations at nonzero
/// rationals. The number of points equals the actual support size.
pub fn recover(a: Allocator, w: Laurent, b: u31, points: []const Q) !Tensor(Q) {
    const F = Family(Q, 1);
    const m = points.len;
    if (m != w.terms.items.len) return error.InvalidShape;
    const exps = try a.alloc(F.Exponent, m);
    defer a.free(exps);
    const xs = try a.alloc(F.Point, m);
    defer a.free(xs);
    const functional = try a.alloc(Q, m);
    defer a.free(functional);
    for (points, w.terms.items, xs, exps, functional) |x, t, *pt, *e, *v| {
        if (x.num == 0) return error.InvalidPoint;
        pt.* = .{x};
        e.* = t.exp;
        v.* = if (t.exp[0] < -@as(i32, b)) Q.zero else try F.monomial(t.exp, .{Q.int(2)});
    }
    const weights = try F.weights(a, xs, exps, functional);
    defer a.free(weights);
    var z = try Tensor(Q).init(a, w.dims);
    errdefer z.deinit();
    for (weights, xs) |weight, x| {
        for (w.terms.items) |t| {
            const scalar = try weight.mul(try F.monomial(t.exp, x));
            for (t.value.data, z.data) |v, *dst| dst.* = try dst.add(try Q.int(v).mul(scalar));
        }
    }
    return z;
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
