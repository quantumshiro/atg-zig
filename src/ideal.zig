//! Full-rank fractional ideals, translated lattices and finite local balls
//! for §16.2–16.4. Exact over a supplied number field and integral basis.
//! No algorithm for computing a maximal order is assumed here.
const std = @import("std");
const math = std.math;
const alg = @import("algebra.zig");
const Q = alg.Rational;
const nf = @import("number_field.zig");

fn floorRatio(x: Q, y: Q) !i128 {
    if (y.num == 0) return error.DivisionByZero;
    return math.cast(i128, @divFloor(@as(i256, x.num) * y.den, @as(i256, y.num) * x.den)) orelse error.Overflow;
}
fn lcm(a: i128, b: i128) !i128 {
    const g: i128 = @intCast(math.gcd(@abs(a), @abs(b)));
    return math.mul(i128, @divExact(a, g), b);
}
fn reduced(q: Q, d: i128) i128 {
    return @mod(q.num, q.den) * @divExact(d, q.den);
}

pub fn Lattice(comptime K: type) type {
    const n = K.degree;
    return struct {
        const Self = @This();
        /// Row Hermite basis in the power coordinates. Use span or fromOrder
        /// to construct the triangular basis before calling reduce.
        basis: [n]K,

        /// Euclidean row operations on any finite list of generators.
        /// The scratch input is permuted and overwritten.
        pub fn span(rows: []K) !Self {
            if (rows.len < n) return error.SingularBasis;
            for (0..n) |j| {
                for (rows[j + 1 ..]) |*row| {
                    while (row.coeff[j].num != 0) {
                        const q = try floorRatio(rows[j].coeff[j], row.coeff[j]);
                        const r = try rows[j].sub(try row.scale(Q.int(q)));
                        rows[j] = row.*;
                        row.* = r;
                    }
                }
                if (rows[j].coeff[j].num == 0) return error.SingularBasis;
                if (rows[j].coeff[j].num < 0) rows[j] = try rows[j].neg();
                for (rows[0..j]) |*row| {
                    const q = try floorRatio(row.coeff[j], rows[j].coeff[j]);
                    row.* = try row.sub(try rows[j].scale(Q.int(q)));
                }
            }
            return .{ .basis = rows[0..n].* };
        }
        pub fn fromBasis(basis: [n]K) !Self {
            var rows = basis;
            return span(&rows);
        }
        pub fn fromOrder(order: K.Order) !Self {
            try order.validate();
            return fromBasis(order.basis);
        }
        pub fn contains(self: Self, x: K) !bool {
            return (try self.reduce(x)).eql(K.zero);
        }
        pub fn subset(self: Self, other: Self) !bool {
            for (self.basis) |x| if (!try other.contains(x)) return false;
            return true;
        }
        pub fn eql(self: Self, other: Self) bool {
            for (self.basis, other.basis) |x, y| if (!x.eql(y)) return false;
            return true;
        }
        pub fn isIdeal(self: Self, order: K.Order) !bool {
            try order.validate();
            for (order.basis) |x| for (self.basis) |y| {
                if (!try self.contains(try x.mul(y))) return false;
            };
            return true;
        }
        pub fn reduce(self: Self, x: K) !K {
            var r = x;
            for (self.basis, 0..) |b, i| {
                if (b.coeff[i].num <= 0) return error.InvalidBasis;
                const q = try floorRatio(r.coeff[i], b.coeff[i]);
                r = try r.sub(try b.scale(Q.int(q)));
            }
            return r;
        }
        /// Relative covolume, equal to the absolute ideal norm for O_K.
        pub fn norm(self: Self, order: K.Order) !Q {
            const unit = try fromOrder(order);
            var v = Q.one;
            for (self.basis, unit.basis, 0..) |x, y, j| {
                v = try v.mul(try x.coeff[j].div(y.coeff[j]));
            }
            return v;
        }
        pub fn scale(self: Self, k: K) !Self {
            var rows: [n]K = undefined;
            for (self.basis, &rows) |b, *x| x.* = try b.mul(k);
            return span(&rows);
        }
        pub fn sum(self: Self, other: Self) !Self {
            var rows = self.basis ++ other.basis;
            return span(&rows);
        }
        pub fn mul(self: Self, other: Self) !Self {
            var rows: [n * n]K = undefined;
            for (self.basis, 0..) |b, i| for (other.basis, 0..) |c, j| {
                rows[i * n + j] = try b.mul(c);
            };
            return span(&rows);
        }
        pub fn pow(self: Self, order: K.Order, exponent: u32) !Self {
            var product = try fromOrder(order);
            var base = self;
            var e = exponent;
            while (e != 0) {
                if (e & 1 != 0) product = try product.mul(base);
                e >>= 1;
                if (e != 0) base = try base.mul(base);
            }
            return product;
        }
        pub fn intersection(self: Self, other: Self) !Self {
            return (try (Coset{ .ideal = self }).meet(.{ .ideal = other })).ideal;
        }
        /// {x | xI ⊆ O}. For a nonmaximal order refuse a noninvertible ideal.
        pub fn inverse(self: Self, order: K.Order) !Self {
            const unit = try fromOrder(order);
            var result = try unit.scale(try K.one.div(self.basis[0]));
            for (self.basis[1..]) |b| result = try result.intersection(try unit.scale(try K.one.div(b)));
            if (!(try self.mul(result)).eql(unit)) return error.NotInvertible;
            return result;
        }

        pub const Coset = struct {
            origin: K = K.zero,
            ideal: Self,

            pub fn contains(self: Coset, x: K) !bool {
                return self.ideal.contains(try x.sub(self.origin));
            }
            /// Intersect translations by imposing one rational-coordinate
            /// congruence at a time. Coprimality is not required.
            pub fn meet(self: Coset, other: Coset) !Coset {
                var z = self;
                const basis = K.Order{ .basis = other.ideal.basis };
                for (0..n) |k| {
                    const shift = (try basis.coordinates(try z.origin.sub(other.origin)))[k];
                    var coeff: [n]Q = undefined;
                    for (z.ideal.basis, &coeff) |v, *c| c.* = (try basis.coordinates(v))[k];
                    try z.impose(coeff, shift);
                }
                z.origin = try z.ideal.reduce(z.origin);
                return z;
            }
            fn impose(self: *Coset, coeff: [n]Q, shift: Q) !void {
                var d = shift.den;
                for (coeff) |x| d = try lcm(d, x.den);
                if (d == 1) return;
                var u: [n]i128 = undefined;
                for (&u, coeff) |*r, x| r.* = reduced(x, d);
                const b = &self.ideal.basis;
                for (1..n) |j| {
                    while (u[j] != 0) {
                        const q = @divTrunc(u[0], u[j]);
                        const r = @rem(u[0], u[j]);
                        const v = try b[0].sub(try b[j].scale(Q.int(q)));
                        b[0] = b[j];
                        b[j] = v;
                        u[0] = u[j];
                        u[j] = r;
                    }
                }
                // u[0] * t = -shift mod d. Extended Euclid gives the
                // offset t and the exact period d/gcd(u[0],d).
                var a0 = d;
                var a1 = u[0];
                var v0: i256 = 0;
                var v1: i256 = 1;
                while (a1 != 0) {
                    const q = @divTrunc(a0, a1);
                    const r = @rem(a0, a1);
                    a0 = a1;
                    a1 = r;
                    const w = v0 - v1 * q;
                    v0 = v1;
                    v1 = w;
                }
                const rhs = -reduced(shift, d);
                if (@rem(rhs, a0) != 0) return error.Disjoint;
                const period = @divExact(d, a0);
                const offset: i128 = @intCast(@mod(v0 * @divExact(rhs, a0), period));
                self.origin = try self.origin.add(try b[0].scale(Q.int(offset)));
                b[0] = try b[0].scale(Q.int(period));
                self.ideal = try fromBasis(b.*);
            }
        };
    };
}

test "fractional ideals and non-coprime cosets in the Gaussian integers" {
    const t = std.testing;
    const K = nf.NumberField(&.{ 1, 0 });
    const L = Lattice(K);
    const O = K.Order.power;
    const unit = try L.fromOrder(O);
    const P = try unit.scale(try K.one.add(K.generator));
    try t.expect(try P.isIdeal(O));
    try t.expectEqual(Q.int(2), try P.norm(O));
    const two = try unit.scale(K.int(2));
    try t.expect((try P.pow(O, 2)).eql(two));
    const inv = try P.inverse(O);
    try t.expect((try inv.mul(P)).eql(unit));
    try t.expectEqual(try Q.init(1, 2), try inv.norm(O));
    const three = try unit.scale(K.int(3));
    const a = L.Coset{ .origin = K.one, .ideal = two };
    const b = L.Coset{ .origin = K.generator, .ideal = three };
    const c = try a.meet(b);
    try t.expect((try c.ideal.norm(O)).eql(Q.int(36)));
    for (0..8) |i| for (0..8) |j| {
        const x = try K.int(i).add(try K.generator.scale(Q.int(j)));
        try t.expectEqual((try a.contains(x)) and (try b.contains(x)), try c.contains(x));
    };
    try t.expectError(error.Disjoint, a.meet(.{ .ideal = P }));
    try t.expect((try a.meet(.{ .origin = K.generator, .ideal = P })).ideal.eql(two));
}

/// A finite place specified by a rational prime and a full ideal basis.
/// The order is expected to be the ring of integers of the chosen field.
pub fn Place(comptime K: type) type {
    const L = Lattice(K);
    const n = K.degree;
    return struct {
        const Self = @This();
        order: K.Order,
        ideal: L,
        p: u32,
        e: u32,
        f: u32,

        fn powMod(ideal: L, x: K, p: u32) !K {
            var acc = K.one;
            var value = try ideal.reduce(x);
            var e = p;
            while (e > 0) {
                if (e & 1 != 0) acc = try ideal.reduce(try acc.mul(value));
                e >>= 1;
                if (e != 0) value = try ideal.reduce(try value.mul(value));
            }
            return acc;
        }

        /// The quotient has order p^f. Frobenius^f = id excludes nilpotents.
        /// In the resulting product of fields, the cokernel of Frobenius−id
        /// has order p exactly when there is just one field.
        pub fn init(order: K.Order, ideal: L, p: u32) !Self {
            if (!alg.isPrime(p)) return error.NotPrime;
            const unit = try L.fromOrder(order);
            if (!try ideal.isIdeal(order) or !try ideal.subset(unit) or !try ideal.contains(K.int(p))) return error.InvalidIdeal;
            const norm = try ideal.norm(order);
            if (norm.den != 1 or norm.num <= 1) return error.InvalidIdeal;
            var size = norm.num;
            var f: u32 = 0;
            while (@rem(size, p) == 0) : (f += 1) size = @divExact(size, p);
            if (size != 1 or f == 0 or f > n) return error.NotPrimeIdeal;
            if (f > 1) {
                var rows: [2 * n]K = undefined;
                @memcpy(rows[0..n], &ideal.basis);
                for (unit.basis, 0..) |v, i| {
                    const frob = try powMod(ideal, v, p);
                    rows[n + i] = try frob.sub(v);
                    var current = frob;
                    for (1..f) |_| current = try powMod(ideal, current, p);
                    if (!try ideal.contains(try current.sub(v))) return error.NotPrimeIdeal;
                }
                const coker = try L.span(&rows);
                if (!(try coker.norm(order)).eql(Q.int(p))) return error.NotPrimeIdeal;
            }
            _ = try ideal.inverse(order);
            var e: u32 = 1;
            var step = ideal;
            while (e < n / f) {
                step = try step.mul(ideal);
                if (!try step.contains(K.int(p))) break;
                e += 1;
            }
            return .{ .order = order, .ideal = ideal, .p = p, .e = e, .f = f };
        }

        pub fn power(self: Self, v: i32) !L {
            const base = if (v < 0) try self.ideal.inverse(self.order) else self.ideal;
            return base.pow(self.order, @abs(v));
        }

        pub fn weight(self: Self) !Q {
            return Q.init(@as(i128, self.e) * self.f, n);
        }
        /// Additive valuation normalized by ord_P(p)=e. Zero gives null.
        pub fn valuation(self: Self, x: K) !?i32 {
            if (x.eql(K.zero)) return null;
            const d = try nf.denominatorQ(&(try self.order.coordinates(x)));
            const y = try x.scale(Q.int(d));
            const norm = try y.norm();
            const v = try nf.valuation(norm, self.p) orelse return error.InvalidField;
            if (norm.den != 1 or v < 0) return error.InvalidOrder;
            const max: u32 = @as(u32, @intCast(v)) / self.f;
            var count: u32 = 0;
            var current = try L.fromOrder(self.order);
            while (count < max) {
                current = try current.mul(self.ideal);
                if (!try current.contains(y)) break;
                count += 1;
            }
            const vd = (try nf.valuation(Q.int(d), self.p)).?;
            return math.cast(i32, @as(i128, count) - @as(i128, self.e) * vd) orelse error.Overflow;
        }
        pub fn idealValuation(self: Self, ideal: L) !i32 {
            var best: i32 = math.maxInt(i32);
            for (ideal.basis) |v| best = @min(best, try self.valuation(v) orelse continue);
            return best;
        }
        pub fn logAbs(self: Self, x: K) !f64 {
            const v = try self.valuation(x) orelse return -math.inf(f64);
            return -@as(f64, @floatFromInt(v)) / @as(f64, @floatFromInt(self.e)) * @log2(@as(f64, @floatFromInt(self.p)));
        }

        pub const Ball = struct {
            place: Self,
            center: K,
            /// ord_P(x-center) ≥ level.
            level: i32,
            pub fn contains(self: Ball, x: K) !bool {
                const v = try self.place.valuation(try x.sub(self.center)) orelse return true;
                return v >= self.level;
            }
        };
    };
}

test "distinguish ramification, inertia, split primes and nonprime residue rings" {
    const t = std.testing;
    const K = nf.NumberField(&.{ 1, 0 });
    const L = Lattice(K);
    const P = Place(K);
    const O = K.Order.power;
    const unit = try L.fromOrder(O);
    const w = try K.one.add(K.generator);
    const two = try P.init(O, try unit.scale(w), 2);
    try t.expectEqual(2, two.e);
    try t.expectEqual(1, two.f);
    try t.expectEqual(-1, (try two.valuation(try K.one.div(w))).?);
    try t.expectEqual(@as(f64, -1), try two.logAbs(K.int(2)));
    try t.expectError(error.NotPrimeIdeal, P.init(O, try unit.scale(K.int(2)), 2));
    const three = try P.init(O, try unit.scale(K.int(3)), 3);
    try t.expectEqual(1, three.e);
    try t.expectEqual(2, three.f);
    try t.expectEqual(Q.one, try three.weight());
    try t.expectEqual(-1, (try three.valuation(try K.generator.div(K.int(3)))).?);
    try t.expectError(error.NotPrimeIdeal, P.init(O, try unit.scale(K.int(5)), 5));
    const v = try K.int(2).add(K.generator);
    const five = try P.init(O, try unit.scale(v), 5);
    try t.expectEqual(try Q.init(1, 2), try five.weight());
    try t.expectEqual(0, (try five.valuation(try K.int(2).sub(K.generator))).?);
    try t.expectEqual(1, (try five.valuation(v)).?);
    try t.expectEqual(-2, try five.idealValuation(try five.power(-2)));
}

/// Impose the indicated finite balls. At every other place x has to lie
/// in base (choose the unit ideal for integrality). The answer is exactly
/// one translate, in fractional ideal coordinates. Centers lie in K.
pub fn finiteCoset(comptime K: type, order: K.Order, base: Lattice(K), balls: []const Place(K).Ball) !Lattice(K).Coset {
    const L = Lattice(K);
    if (!try base.isIdeal(order)) return error.InvalidIdeal;
    const unit = try L.fromOrder(order);
    var result = L.Coset{ .ideal = base };
    // Relax each named place just far enough to include its translated
    // ball. This does not change any requirements at other places.
    for (balls, 0..) |ball, i| {
        const p = ball.place;
        if (!(try L.fromOrder(p.order)).eql(unit)) return error.OrderMismatch;
        for (balls[0..i]) |prev| if (prev.place.ideal.eql(p.ideal)) return error.DuplicatePlace;
        const old = try p.idealValuation(base);
        const center = try p.valuation(ball.center) orelse ball.level;
        const new = @min(center, ball.level);
        result.ideal = try result.ideal.mul(try p.power(try math.sub(i32, new, old)));
    }
    for (balls) |ball| {
        const p = ball.place;
        // Clear denominators of the entire current translate and of
        // the center. Then a single integral prime power tests membership.
        var d = try nf.denominatorQ(&(try order.coordinates(ball.center)));
        d = try lcm(d, try nf.denominatorQ(&(try order.coordinates(result.origin))));
        for (result.ideal.basis) |x| d = try lcm(d, try nf.denominatorQ(&(try order.coordinates(x))));
        const vd = (try nf.valuation(Q.int(d), p.p)).?;
        const level = math.cast(i32, @as(i128, ball.level) + @as(i128, p.e) * vd) orelse return error.Overflow;
        if (level <= 0) continue;
        const modulus = try (try p.power(level)).scale(K.rational(try Q.init(1, d)));
        result = try result.meet(.{ .ideal = modulus, .origin = ball.center });
    }
    return result;
}

test "CRT at conjugate primes allows denominators only at the designated place" {
    const t = std.testing;
    const K = nf.NumberField(&.{ 1, 0 });
    const L = Lattice(K);
    const P = Place(K);
    const O = K.Order.power;
    const unit = try L.fromOrder(O);
    const v = try K.int(2).add(K.generator);
    const w = try K.int(2).sub(K.generator);
    const p = try P.init(O, try unit.scale(v), 5);
    const q = try P.init(O, try unit.scale(w), 5);
    const ideal = try unit.scale(K.int(8));
    const balls = &[_]P.Ball{
        .{ .place = p, .center = try K.one.div(K.int(5)), .level = 2 },
        .{ .place = q, .center = K.one, .level = 1 },
    };
    const result = try finiteCoset(K, O, ideal, balls);
    for (balls) |ball| {
        try t.expect(try ball.contains(result.origin));
        try t.expectEqual(ball.level, try ball.place.idealValuation(result.ideal));
    }
    try t.expect(try ideal.contains(try result.origin.mul(v)));
    try t.expectEqual(-1, (try p.valuation(result.origin)).?);
    try t.expectEqual(0, (try q.valuation(result.origin)).?);
    const expected = try (try ideal.mul(try p.power(2))).mul(q.ideal);
    try t.expect(expected.eql(result.ideal));
    try t.expectError(error.DuplicatePlace, finiteCoset(K, O, ideal, &.{ balls[0], balls[0] }));
}

test "CRT at a ramified prime and a non-power integral basis" {
    const t = std.testing;
    const K = nf.NumberField(&.{ -5, 0 });
    const L = Lattice(K);
    const P = Place(K);
    const phi = try (try K.one.add(K.generator)).scale(try Q.init(1, 2));
    const O = K.Order{ .basis = .{ K.one, phi } };
    const unit = try L.fromOrder(O);
    const p = try P.init(O, try unit.scale(K.generator), 5);
    try t.expectEqual(2, p.e);
    const b = P.Ball{ .place = p, .center = try phi.div(K.int(5)), .level = -1 };
    const c = try finiteCoset(K, O, unit, &.{b});
    try t.expect(try b.contains(c.origin));
    try t.expectEqual(try Q.init(1, 5), try c.ideal.norm(O));
}

const C = alg.Complex;
const ComplexOps = alg.Ops(C);
const RealMatrix = @import("matrix.zig").Matrix(f64);
fn realPair(x: C, y: C) f64 {
    return @mulAdd(f64, x.re, y.re, x.im * y.im);
}

/// Finite search in a translated ideal at all archimedean places. Give
/// both conjugates of each complex place. The starting point is obtained
/// by real least squares in the scaled embedding coordinates. The final
/// finite-place test is exact; the archimedean comparisons use binary64.
/// SearchExhausted only refers to the specified coefficient cube.
pub fn search(comptime K: type, a: std.mem.Allocator, coset: Lattice(K).Coset, emb: K.Embeddings, centers: [K.degree]C, radii: [K.degree]f64, window: usize) !K {
    const n = K.degree;
    const base = try math.add(usize, try math.mul(usize, window, 2), 1);
    const trials = try math.powi(usize, base, n);
    const R = alg.Ops(f64);
    var matrix = try RealMatrix.init(a, n, n);
    defer matrix.deinit();
    var rhs = try RealMatrix.init(a, n, 1);
    defer rhs.deinit();
    for (emb.roots, centers, radii) |z, center, radius| {
        if (try R.check(radius) <= 0) return error.InvalidRadius;
        const y = try ComplexOps.sub(center, try coset.origin.at(z));
        var row: [n]C = undefined;
        for (coset.ideal.basis, &row) |v, *x| x.* = try v.at(z);
        const scale = try R.check(1 / radius / radius);
        for (row, 0..) |x, i| {
            rhs.data[i] = try R.check(rhs.data[i] + scale * realPair(x, y));
            for (row, 0..) |u, j| {
                matrix.set(i, j, try R.check(matrix.get(i, j) + scale * realPair(x, u)));
            }
        }
    }
    var solution = try matrix.solve(a, rhs);
    defer solution.deinit();
    var seed: [n]i128 = undefined;
    for (&seed, solution.data) |*v, x| {
        if (!math.isFinite(x) or @abs(x) >= 0x1p127) return error.Overflow;
        v.* = @intFromFloat(@round(x));
    }
    trials: for (0..trials) |i| {
        var k = i;
        var y = coset.origin;
        for (seed, coset.ideal.basis) |s, v| {
            const digit = k % base;
            k /= base;
            const offset: i128 = if (digit % 2 == 0) @intCast(digit / 2) else -@as(i128, @intCast(digit / 2 + 1));
            y = try y.add(try v.scale(Q.int(try math.add(i128, s, offset))));
        }
        for (emb.roots, centers, radii) |z, c, r| {
            const diff = try ComplexOps.sub(try y.at(z), c);
            if (try R.check(ComplexOps.abs(diff)) > r) continue :trials;
        }
        if (!try coset.contains(y)) return error.InvalidWitness;
        return y;
    }
    return error.SearchExhausted;
}

test "finite and complex balls admit one simultaneous element" {
    const t = std.testing;
    const K = nf.NumberField(&.{ 1, 0 });
    const O = K.Order.power;
    const unit = try Lattice(K).fromOrder(O);
    const five = try Place(K).init(O, try unit.scale(try K.int(2).add(K.generator)), 5);
    const ball = Place(K).Ball{ .place = five, .center = K.one, .level = 1 };
    const other = try Place(K).init(O, try unit.scale(try K.int(2).sub(K.generator)), 5);
    const second = Place(K).Ball{ .place = other, .center = K.one, .level = 1 };
    const coset = try finiteCoset(K, O, unit, &.{ ball, second });
    const emb = try K.embeddings(.{ .init(0, 1), .init(0, -1) }, 0);
    const centers = [2]C{ .init(21.1, 10.2), .init(21.1, -10.2) };
    const x = try search(K, t.allocator, coset, emb, centers, .{ 0.5, 0.5 }, 2);
    try t.expect(try ball.contains(x));
    try t.expect(try second.contains(x));
    try t.expect(x.eql(try K.int(21).add(try K.generator.scale(Q.int(10)))));
    try t.expectError(error.SearchExhausted, search(K, t.allocator, coset, emb, centers, .{ 0.01, 0.01 }, 2));
}
