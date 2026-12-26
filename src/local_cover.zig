//! Finite form of Lemma 16.3, with exact rational enclosures.
//! The underlying NumberField assumes a monic irreducible polynomial.
//! Supply a maximal order for the number-field discriminant in the lemma.
const std = @import("std");
const alg = @import("algebra.zig");
const nf = @import("number_field.zig");
const ideal = @import("ideal.zig");
const Q = alg.Rational;
const math = std.math;

fn abs(x: Q) !Q {
    return if (x.num >= 0) x else x.neg();
}

pub const Point = struct {
    re: Q,
    im: Q,

    pub fn real(x: Q) Point {
        return .{ .re = x, .im = Q.zero };
    }
    pub fn conj(x: Point) !Point {
        return .{ .re = x.re, .im = try x.im.neg() };
    }
    pub fn add(x: Point, y: Point) !Point {
        return .{ .re = try x.re.add(y.re), .im = try x.im.add(y.im) };
    }
    pub fn sub(x: Point, y: Point) !Point {
        return .{ .re = try x.re.sub(y.re), .im = try x.im.sub(y.im) };
    }
    pub fn mul(x: Point, y: Point) !Point {
        return .{
            .re = try (try x.re.mul(y.re)).sub(try x.im.mul(y.im)),
            .im = try (try x.re.mul(y.im)).add(try x.im.mul(y.re)),
        };
    }
    pub fn norm2(x: Point) !Q {
        return (try x.re.mul(x.re)).add(try x.im.mul(x.im));
    }
    /// Rational upper bound for the complex modulus.
    pub fn l1(x: Point) !Q {
        return (try abs(x.re)).add(try abs(x.im));
    }
    pub fn eql(x: Point, y: Point) bool {
        return x.re.eql(y.re) and x.im.eql(y.im);
    }
    pub fn check(x: Point) !void {
        if (x.re.den <= 0 or x.im.den <= 0) return error.InvalidPoint;
    }
};

pub const Disk = struct {
    center: Point,
    radius: Q = Q.zero,

    pub const zero = Disk.real(Q.zero, Q.zero);
    pub const one = Disk.real(Q.one, Q.zero);

    pub fn real(q: Q, r: Q) Disk {
        return .{ .center = .real(q), .radius = r };
    }
    pub fn conj(x: Disk) !Disk {
        return .{ .center = try x.center.conj(), .radius = x.radius };
    }
    pub fn eql(x: Disk, y: Disk) bool {
        return x.center.eql(y.center) and x.radius.eql(y.radius);
    }
    pub fn check(x: Disk) !void {
        try x.center.check();
        if (x.radius.den <= 0 or x.radius.num < 0) return error.InvalidRadius;
    }
    pub fn disjoint(x: Disk, y: Disk) !bool {
        const r = try x.radius.add(y.radius);
        return (try (try x.center.sub(y.center)).norm2()).order(try r.mul(r)) == .gt;
    }
    pub fn contains(x: Disk, y: Disk) !bool {
        if (x.radius.order(y.radius) == .lt) return false;
        const r = try x.radius.sub(y.radius);
        return (try (try x.center.sub(y.center)).norm2()).order(try r.mul(r)) != .gt;
    }
    pub fn add(x: Disk, y: Disk) !Disk {
        return .{ .center = try x.center.add(y.center), .radius = try x.radius.add(y.radius) };
    }
    pub fn sub(x: Disk, y: Disk) !Disk {
        return .{ .center = try x.center.sub(y.center), .radius = try x.radius.add(y.radius) };
    }
    pub fn neg(x: Disk) !Disk {
        return Disk.zero.sub(x);
    }
    /// An upper bound for |z|² on the closed disk. This is exact for
    /// a singleton or a center on either coordinate axis.
    pub fn squaredUpper(x: Disk) !Q {
        const twice = try Q.int(2).mul(try x.center.l1());
        return (try x.center.norm2()).add(try x.radius.mul(try twice.add(x.radius)));
    }
    pub fn mul(x: Disk, y: Disk) !Disk {
        const a = try x.radius.mul(try (try y.center.l1()).add(y.radius));
        const b = try y.radius.mul(try x.center.l1());
        return .{ .center = try x.center.mul(y.center), .radius = try a.add(b) };
    }

    /// Inversion maps a closed disk avoiding zero to a closed disk.
    pub fn reciprocal(x: Disk) !Disk {
        const den = try (try x.center.norm2()).sub(try x.radius.mul(x.radius));
        if (den.num <= 0) return error.DivisionByZero;
        return .{
            .center = .{ .re = try x.center.re.div(den), .im = try (try x.center.im.neg()).div(den) },
            .radius = try x.radius.div(den),
        };
    }
    pub fn div(x: Disk, y: Disk) !Disk {
        return x.mul(try y.reciprocal());
    }

    /// Horner evaluation on an enclosure of one algebraic root.
    pub fn image(x: Disk, v: anytype) !Disk {
        var result = Disk.real(Q.zero, Q.zero);
        var i: usize = v.coeff.len;
        while (i != 0) {
            i -= 1;
            result = try result.mul(x);
            result.center.re = try result.center.re.add(v.coeff[i]);
        }
        return result;
    }
};

/// Check a list of disjoint isolating disks using |f(c)| ≤ r^n.
/// The degree-n monic polynomial factors as the product of all n
/// distances from c in modulus. At least one root lies in each disk,
/// so pairwise disjointness accounts for the whole list of embeddings.
pub fn isolate(comptime K: type, disks: [K.degree]Disk) !void {
    for (disks, 0..) |d, i| {
        try d.check();
        for (disks[0..i]) |prev| if (!try prev.disjoint(d)) return error.OverlappingRoots;
        var p = Point.real(Q.one);
        var j: usize = K.degree;
        while (j != 0) {
            j -= 1;
            p = try p.mul(d.center);
            p.re = try p.re.add(Q.int(K.defining_coefficients[j]));
        }
        if ((try p.l1()).order(try alg.Ops(Q).pow(d.radius, K.degree)) == .gt) return error.UncertifiedRoot;
    }
}

pub const Interval = struct {
    lo: i128,
    hi: i128,
    middle: i128,

    fn around(center: Q, error_bound: Q) !Interval {
        const l = try center.sub(error_bound);
        const u = try center.add(error_bound);
        const lo = @divFloor(l.num, l.den) + @as(i128, @intFromBool(@mod(l.num, l.den) != 0));
        const hi = @divFloor(u.num, u.den);
        if (lo > hi) return error.NoPoint;
        var m = @divFloor(center.num, center.den);
        if (@mod(center.num, center.den) > @divFloor(center.den, 2)) m += 1;
        return .{ .lo = lo, .hi = hi, .middle = math.clamp(m, lo, hi) };
    }
    fn cycle(interval: Interval, index: *i128) bool {
        if (index.* == interval.hi) index.* = interval.lo else index.* += 1;
        return index.* != interval.middle;
    }
};

pub const Threshold = struct {
    required: Q,
    actual: Q,

    pub fn sufficient(t: Threshold) bool {
        return t.required.order(t.actual) != .gt;
    }
};

pub fn Problem(comptime K: type) type {
    const n = K.degree;
    const L = ideal.Lattice(K);
    return struct {
        const Self = @This();
        order: K.Order,
        roots: [n]Disk,
        /// One per embedding, with the same radius and conjugate
        /// centers at the two embeddings of a complex place.
        targets: [n]Disk,
        /// At unlisted finite places require membership in this ideal.
        /// The default is the ring of integers.
        base: ?L = null,
        finite: []const ideal.Place(K).Ball = &.{},

        pub const Witness = struct {
            value: K,
            coset: L.Coset,
            tested: usize,
            box: [n]Interval,
            threshold: Threshold,
        };

        pub fn validate(p: Self) !L.Coset {
            try isolate(K, p.roots);
            for (p.roots, p.targets) |root, t| {
                try t.check();
                if (t.radius.num == 0) return error.InvalidRadius;
                const c = try root.conj();
                const u = try t.conj();
                for (p.roots, p.targets) |other, y| {
                    if (other.eql(c) and y.eql(u)) break;
                } else return error.InvalidConjugate;
            }
            const base = if (p.base) |b| try L.fromBasis(b.basis) else try L.fromOrder(p.order);
            return ideal.finiteCoset(K, p.order, base, p.finite);
        }

        fn sizes(p: Self, coset: L.Coset) !Threshold {
            const disc = try abs(try p.order.discriminant());
            if (disc.num == 0) return error.SingularBasis;
            const c = try alg.Ops(Q).pow(Q.int(n), n);
            var product = Q.one;
            for (p.targets) |y| product = try product.mul(y.radius);
            return .{ .required = try (try c.mul(disc)).mul(try coset.ideal.norm(p.order)), .actual = product };
        }

        /// Equivalent multiplicative form of the weighted log bound.
        pub fn threshold(p: Self) !Threshold {
            return p.sizes(try p.validate());
        }

        /// Trace duality recovers every integral basis coefficient of
        /// x−origin. Each closed local ball bounds its contribution.
        fn limits(p: Self, coset: L.Coset) ![n]Interval {
            const dual = try K.traceDual(coset.ideal.basis);
            var box: [n]Interval = undefined;
            for (dual, &box) |w, *interval| {
                var c = try (try (try coset.origin.mul(w)).trace()).neg();
                var rad = Q.zero;
                for (p.roots, p.targets) |root, t| {
                    const term = try (try root.image(w)).mul(t);
                    c = try c.add(term.center.re);
                    rad = try rad.add(term.radius);
                }
                interval.* = try Interval.around(c, rad);
            }
            return box;
        }

        const Check = enum { inside, outside, undecided };
        fn testPoint(p: Self, x: K) !Check {
            var certain = true;
            for (p.roots, p.targets) |root, t| {
                const actual = try root.image(x);
                if (try t.disjoint(actual)) return .outside;
                if (!try t.contains(actual)) certain = false;
            }
            return if (certain) .inside else .undecided;
        }

        /// Check a supplied element against all finite and infinite places.
        pub fn verifyValue(p: Self, x: K) !void {
            const c = try p.validate();
            if (!try c.contains(x)) return error.InvalidWitness;
            for (p.finite) |b| if (!try b.contains(x)) return error.InvalidWitness;
            switch (try p.testPoint(x)) {
                .inside => {},
                .outside => return error.InvalidWitness,
                .undecided => return error.UnresolvedEmbedding,
            }
        }

        pub fn verify(p: Self, w: Witness) !void {
            const c = try p.validate();
            if (!c.origin.eql(w.coset.origin) or !c.ideal.eql(w.coset.ideal) or
                !try c.contains(w.value) or try p.testPoint(w.value) != .inside) return error.InvalidWitness;
            for (p.finite) |b| if (!try b.contains(w.value)) return error.InvalidWitness;
            if (!std.meta.eql(try p.sizes(c), w.threshold) or !std.meta.eql(try p.limits(c), w.box)) return error.InvalidWitness;
        }

        /// Enumerate the full coefficient box. NoPoint means every
        /// candidate was excluded. An inconclusive disk, finite budget
        /// or integer overflow is reported separately.
        pub fn solve(p: Self, max_candidates: usize) !Witness {
            const coset = try p.validate();
            const size = try p.sizes(coset);
            const box = try p.limits(coset);
            var z: [n]i128 = undefined;
            for (box, &z) |row, *i| i.* = row.middle;
            var uncertain = false;
            var tested: usize = 0;
            while (true) {
                if (tested == max_candidates) return error.CandidateLimit;
                tested += 1;
                var x = coset.origin;
                for (z, coset.ideal.basis) |k, b| x = try x.add(try b.scale(Q.int(k)));
                switch (try p.testPoint(x)) {
                    .outside => {},
                    .undecided => uncertain = true,
                    .inside => {
                        const w = Witness{ .value = x, .tested = tested, .box = box, .coset = coset, .threshold = size };
                        try p.verify(w);
                        return w;
                    },
                }
                for (box, &z) |row, *i| {
                    if (row.cycle(i)) break;
                } else return if (uncertain) error.UnresolvedEmbedding else error.NoPoint;
            }
        }
    };
}

test "trace dual box, Gaussian conjugates, exact threshold and local powers" {
    const t = std.testing;
    const K = nf.NumberField(&.{ 1, 0 });
    const O = K.Order.power;
    const unit = try ideal.Lattice(K).fromOrder(O);
    const p = try ideal.Place(K).init(O, try unit.scale(try K.int(2).add(K.generator)), 5);
    const q = try ideal.Place(K).init(O, try unit.scale(try K.int(2).sub(K.generator)), 5);
    const root = Disk{ .center = .{ .re = Q.zero, .im = Q.one } };
    const center = Disk{ .center = .{ .re = Q.int(21), .im = Q.int(10) }, .radius = Q.int(20) };
    var problem = Problem(K){ .order = O, .roots = .{ root, try root.conj() }, .targets = .{ center, try center.conj() }, .finite = &.{ .{ .place = p, .level = 1, .center = K.one }, .{ .place = q, .level = 1, .center = K.one } } };
    const w = try problem.solve(10);
    try t.expect(w.value.eql(try K.int(21).add(try K.generator.scale(Q.int(10)))));
    try t.expect(w.threshold.required.eql(Q.int(400)) and w.threshold.actual.eql(Q.int(400)));
    try t.expect(w.threshold.sufficient());
    var changed = w;
    changed.value = K.zero;
    try t.expectError(error.InvalidWitness, problem.verify(changed));
    try t.expectError(error.CandidateLimit, problem.solve(0));
    problem.targets[1].radius = Q.one;
    try t.expectError(error.InvalidConjugate, problem.solve(1));
    problem.targets = @splat(Disk.real(Q.int(4), try Q.init(1, 4)));
    try t.expectError(error.NoPoint, problem.solve(128));
}

test "root enclosures, ambiguity and invalid input" {
    const t = std.testing;
    const K = nf.NumberField(&.{ -2, 0 });
    const r = try Q.init(1, 100);
    const x = try Q.init(141421, 100000);
    const disks = [2]Disk{ .real(x, r), .real(try x.neg(), r) };
    var p = Problem(K){ .order = K.Order.power, .roots = disks, .targets = .{ .real(x, Q.one), .real(try x.neg(), Q.one) } };
    const answer = try p.solve(100);
    try p.verify(answer);
    try t.expect(answer.value.eql(K.generator));
    p.targets = disks;
    for (&p.targets) |*d| d.radius = try Q.init(1, 1000);
    try t.expectError(error.UnresolvedEmbedding, p.solve(100));
    p.roots[0].radius = Q.zero;
    try t.expectError(error.UncertifiedRoot, p.solve(1));
    p.roots = @splat(disks[0]);
    try t.expectError(error.OverlappingRoots, p.solve(1));
}

test "rational disk inversion and squared modulus upper bounds" {
    const check = std.testing;
    const disk = Disk.real(Q.int(2), Q.one);
    const inverse = try disk.reciprocal();
    try check.expect(try inverse.contains(.real(try Q.init(1, 3), Q.zero)));
    try check.expect(try inverse.contains(Disk.one));
    try check.expectEqual(Q.one, try inverse.squaredUpper());
    try check.expectError(error.DivisionByZero, Disk.real(Q.one, Q.one).reciprocal());
    const imaginary = Disk{ .center = .{ .re = Q.zero, .im = Q.int(3) } };
    const product = try imaginary.mul(try imaginary.reciprocal());
    try check.expect(product.eql(Disk.one));
}
