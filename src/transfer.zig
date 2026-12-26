//! Finite computations in §16. The general transfer theorems over
//! sequences of instances are proved in AtgCheck.S16Theorem.
const std = @import("std");
const math = std.math;
const alg = @import("algebra.zig");
const nf = @import("number_field.zig");
pub const local = @import("local_cover.zig");
pub const samples = @import("interpolation_grid.zig");
pub const Chart = @import("transfer_chart.zig").Chart;
pub const Multiplier = @import("transfer_multiplier.zig").Multiplier;
pub const PrimeTransfer = @import("transfer_prime.zig").PrimeTransfer;
pub const ArchTransfer = @import("transfer_arch.zig").ArchTransfer;
pub const Menu = @import("transfer_menu.zig").Menu;
pub const levelForBits = @import("transfer_multiplier.zig").levelForBits;
pub const coveringRadius = @import("transfer_multiplier.zig").coveringRadius;
test {
    std.testing.refAllDecls(@This());
}
const Family = @import("polynomial.zig").Family;
const Tensor = @import("tensor.zig").Tensor;
const Allocator = std.mem.Allocator;
const Q = alg.Rational;
const C = alg.Complex;
const RC = alg.Ops(C);
const finite = alg.Ops(f64).check;

pub const Ball = struct {
    /// Local degree [K_v:Q_v]. At infinity count each conjugate pair once
    /// with local_degree=2. A finite radius is rounded *down* by finiteBall.
    local_degree: usize,
    log_radius: f64,
    pub fn finiteBall(p: u32, e: u32, f: u32, cap: f64) !Ball {
        if (!alg.isPrime(p)) return error.NotPrime;
        if (e == 0 or f == 0) return error.InvalidParameter;
        const unit = @log2(@as(f64, @floatFromInt(p))) / @as(f64, @floatFromInt(e));
        const k = @floor(try finite(cap) / unit);
        return .{ .local_degree = try math.mul(usize, e, f), .log_radius = try finite(k * unit) };
    }
};
pub const Cover = struct {
    weighted: f64,
    threshold: f64,
    pub fn sufficient(self: Cover) bool {
        return self.weighted >= self.threshold;
    }
};
/// The numerical inequality in Lemma 16.3. Input balls use one record for
/// each nontrivial local condition, unlisted radii are one.
pub fn covering(degree: usize, log_abs_disc: f64, balls: []const Ball) !Cover {
    if (degree == 0 or try finite(log_abs_disc) < 0) return error.InvalidParameter;
    const r: f64 = @floatFromInt(degree);
    var sum: f64 = 0;
    for (balls) |b| {
        if (b.local_degree == 0 or b.local_degree > degree) return error.InvalidDegree;
        sum += @as(f64, @floatFromInt(b.local_degree)) / r * try finite(b.log_radius);
    }
    return .{ .weighted = try finite(sum), .threshold = try finite(@log2(r) + log_abs_disc / r) };
}

/// Parameters common to the finite inequalities accompanying Theorems 16.4
/// and 16.7. All log errors here are absolute and use base two.
pub const Limits = struct {
    t: u32,
    q: u32,
    k: u32,
    b: u32,
    selected_error_log: f64,
    selected_trace_error_log: f64,
    finite_error_log: f64,
    arch_cover_lower: f64,
    finite_cover_lower: f64,
    gap_after_exceptions: f64,
    log_signed_products: f64,
    pub fn init(P: f64, H: f64, Qbits: f64, g: f64, rho: f64, t: u32, p: u32) !Limits {
        if (try finite(P) < 1 or try finite(H) < P or try finite(Qbits) < 0 or !(g > 0 and g < 1) or !(rho > 0 and rho <= 1) or t == 0) return error.InvalidParameter;
        if (!alg.isPrime(p)) return error.NotPrime;
        const tf: f64 = @floatFromInt(t);
        const qf = integerRoot(P, 10, false);
        const bf = integerRoot(P, 20, true);
        if (qf > math.maxInt(u32) or bf > math.maxInt(u32)) return error.Overflow;
        const k: u32 = @intFromFloat(@floor(g * g * tf));
        const kf: f64 = @floatFromInt(k);
        const budget = g * g * tf * Qbits;
        const used = try finite(qf + 5 * tf * H);
        const logp = @log2(@as(f64, @floatFromInt(p)));
        // Stable recurrence for log2(sum_{j<=k} binom(t,j)).
        var s: f64 = 0;
        var term: f64 = 0;
        for (0..k) |j| {
            term += @log2(@as(f64, @floatFromInt(t - j)) / @as(f64, @floatFromInt(j + 1)));
            s = @max(s, term) + math.log1p(@exp2(-@abs(s - term))) / math.ln2;
        }
        return .{
            .t = t,
            .q = @intFromFloat(qf),
            .k = k,
            .b = @intFromFloat(bf),
            .selected_error_log = try finite(3 * tf * H - budget),
            .selected_trace_error_log = try finite(3 * tf * H - 2 * budget / 3),
            .finite_error_log = try finite((tf - 1) * H - 2 * Qbits / 3),
            .arch_cover_lower = try finite(rho * budget / 3 - used),
            .finite_cover_lower = try finite(rho * (Qbits / 3 - logp) - used),
            .gap_after_exceptions = tf * g - 2 * kf * (1 + g),
            .log_signed_products = 2 * (kf + s),
        };
    }
    fn integerRoot(x: f64, degree: u32, up: bool) f64 {
        const d: f64 = @floatFromInt(degree);
        var y = @floor(@exp2(@log2(x) / d));
        if (y > math.maxInt(u32) + 1) return y;
        while (math.pow(f64, y, d) > x) y -= 1;
        while (math.pow(f64, y + 1, d) <= x) y += 1;
        return y + @as(f64, @floatFromInt(@intFromBool(up and math.pow(f64, y, d) < x)));
    }
};

/// Equation (16.6). Without the optional congruent target this is T^⊗t.
pub fn correctedPower(comptime K: type, a: Allocator, x: Tensor(K), y: ?Tensor(K), t: u32, k: u32) !Tensor(K) {
    if (k > t) return error.InvalidParameter;
    const target = y orelse return x.power(a, t);
    var f = try Family(K, 1).init(a, x.dims);
    defer f.deinit();
    var diff = try target.sub(a, x);
    defer diff.deinit();
    try f.addTerm(.{0}, x);
    try f.addTerm(.{1}, diff);
    var p = try f.powerTruncated(a, t, .{math.cast(i32, k) orelse return error.Overflow});
    defer p.deinit();
    return p.evaluate(a, .{alg.Ops(K).one});
}
/// Retain at most k Y-T factors and at most k T-V factors independently.
pub fn selectedPower(comptime K: type, a: Allocator, x: Tensor(K), y: ?Tensor(K), v: Tensor(K), t: u32, k: u32) !Tensor(K) {
    if (k > t) return error.InvalidParameter;
    var f = try Family(K, 2).init(a, x.dims);
    defer f.deinit();
    var diff = try x.sub(a, v);
    defer diff.deinit();
    try f.addTerm(.{ 0, 0 }, v);
    try f.addTerm(.{ 0, 1 }, diff);
    if (y) |target| {
        var correction = try target.sub(a, x);
        defer correction.deinit();
        try f.addTerm(.{ 1, 0 }, correction);
    }
    const cutoff = math.cast(i32, k) orelse return error.Overflow;
    var p = try f.powerTruncated(a, t, .{ cutoff, cutoff });
    defer p.deinit();
    return p.evaluate(a, @splat(alg.Ops(K).one));
}

pub fn Decomposition(comptime S: type) type {
    return struct {
        g: Tensor(Q),
        z: Tensor(S),
        l: Tensor(S),
        pub fn deinit(self: *@This()) void {
            self.g.deinit();
            self.z.deinit();
            self.l.deinit();
            self.* = undefined;
        }
    };
}
pub const Selected = struct {
    embedding: usize,
    approximation: Tensor(C),
};
pub fn Transfer(comptime K: type) type {
    return struct {
        pub fn embed(a: Allocator, u: Tensor(K), root: C) !Tensor(C) {
            var t = try Tensor(C).init(a, u.dims);
            errdefer t.deinit();
            for (u.data, t.data) |x, *y| y.* = try x.at(root);
            return t;
        }
        pub fn include(a: Allocator, u: Tensor(Q)) !Tensor(K) {
            const t = try Tensor(K).init(a, u.dims);
            for (u.data, t.data) |x, *y| y.* = K.rational(x);
            return t;
        }
        pub fn trace(a: Allocator, u: Tensor(K), xi: K) !Tensor(Q) {
            var out = try Tensor(Q).init(a, u.dims);
            errdefer out.deinit();
            for (u.data, out.data) |x, *y| y.* = try (try xi.mul(x)).trace();
            return out;
        }
        /// Computes Z = -Σσ σ(ξ) Zσ. List both embeddings of a selected
        /// complex place. Residual L is measured rather than assumed small.
        pub fn archimedean(a: Allocator, roots: K.Embeddings, x: Tensor(Q), y: ?Tensor(Q), t0: Tensor(K), xi: K, selected: []const Selected, t: u32, k: u32, q: u32) !Decomposition(C) {
            if (t == 0 or q == 0 or !std.mem.eql(usize, x.dims, t0.dims)) return error.InvalidParameter;
            if (y) |target| {
                if (!target.sameShape(x)) return error.InvalidShape;
                for (target.data, x.data) |v, u| if (!(try v.sub(u)).multiple(2, q)) return error.NotCongruent;
            }
            for (x.data) |u| if (u.den != 1) return error.NonIntegral;
            var target = if (y) |u| try include(a, u) else null;
            defer if (target) |*v| v.deinit();
            var power = try correctedPower(K, a, t0, target, t, k);
            defer power.deinit();
            var g = try trace(a, power, xi);
            errdefer g.deinit();
            var xt = try x.power(a, t);
            defer xt.deinit();
            if (y) |yy| {
                var yt = try yy.power(a, t);
                defer yt.deinit();
                for (g.data, xt.data, yt.data) |*u, b, c| u.* = try u.sub(try c.sub(b));
            }
            for (g.data) |v| if (!v.multiple(2, q)) return error.NotDivisible;
            var z = try Tensor(C).init(a, xt.dims);
            errdefer z.deinit();
            for (selected, 0..) |s, i| {
                if (s.embedding >= K.degree) return error.InvalidIndex;
                for (selected[0..i]) |prior| if (prior.embedding == s.embedding) return error.DuplicateIndex;
                const r = roots.roots[s.embedding];
                const c = try xi.at(r);
                var source = try embed(a, t0, r);
                defer source.deinit();
                var goal = if (target) |u| try embed(a, u, r) else null;
                defer if (goal) |*v| v.deinit();
                var zs = try selectedPower(C, a, source, goal, s.approximation, t, k);
                defer zs.deinit();
                for (z.data, zs.data) |*out, v| out.* = try RC.sub(out.*, try RC.mul(c, v));
            }
            var l = try Tensor(C).init(a, xt.dims);
            errdefer l.deinit();
            for (l.data, xt.data, g.data, z.data) |*v, w, h, u| v.* = try RC.sub(C.init((try w.sub(h)).toFloat(), 0), u);
            return .{ .g = g, .z = z, .l = l };
        }

        /// Finite-place corrections M_v are subtracted before taking the
        /// trace. Check the entire identity over Q, including the sign of Z.
        pub fn correctedTrace(a: Allocator, x: Tensor(Q), u: Tensor(K), xi: K, corrections: []const Tensor(K), q: u32) !Decomposition(Q) {
            if (!std.mem.eql(usize, x.dims, u.dims) or q == 0) return error.InvalidShape;
            var corrected = try u.scale(a, xi);
            defer corrected.deinit();
            var z = try Tensor(Q).init(a, x.dims);
            errdefer z.deinit();
            for (corrections) |v| {
                if (!u.sameShape(v)) return error.InvalidShape;
                for (corrected.data, v.data, z.data) |*dst, c, *y| {
                    dst.* = try dst.sub(c);
                    y.* = try y.add(try c.trace());
                }
            }
            var g = try trace(a, corrected, K.one);
            errdefer g.deinit();
            for (g.data) |v| if (!v.multiple(2, q)) return error.NotDivisible;
            var l = try Tensor(Q).init(a, x.dims);
            errdefer l.deinit();
            for (l.data, x.data, g.data, z.data) |*v, w, h, s| v.* = try (try w.sub(h)).sub(s);
            return .{ .g = g, .z = z, .l = l };
        }
    };
}

/// (16.11) over Q. Supply the reduced powered numerator, and d(a)^D
/// evaluated at the local point. Only the monomial scalars are lifted.
pub fn localCorrection(comptime n: usize, a: Allocator, poly: Family(Q, n), point: [n]Q, chart_den: Q, xi: Q, p: u32, q: u7) !Tensor(Q) {
    if (!alg.isPrime(p)) return error.NotPrime;
    if (q == 0) return error.InvalidParameter;
    const scalar = try xi.div(chart_den);
    var d: i128 = 1;
    for (poly.terms.items) |t| d = try nf.denominatorQ(&.{ try Q.init(1, d), try Q.init(1, try nf.denominatorQ(t.value.data)) });
    const step = try Q.int(d).mul(try alg.Ops(Q).pow(Q.int(2), q));
    var out = try Tensor(Q).init(a, poly.dims);
    errdefer out.deinit();
    for (poly.terms.items) |t| {
        const local_value = try scalar.mul(try Family(Q, n).monomial(t.exp, point));
        const lift = try nf.lift(step, &.{.{ .p = p, .value = local_value }}, Q.zero);
        for (out.data, t.value.data) |*dst, c| dst.* = try dst.add(try lift.mul(c));
    }
    return out;
}

test "bounds on radii and both error budgets" {
    const c = try covering(2, 3, &.{ .{ .local_degree = 1, .log_radius = 8 }, .{ .local_degree = 1, .log_radius = -2 }, try Ball.finiteBall(2, 1, 1, -1) });
    try std.testing.expect(c.sufficient());
    try std.testing.expectEqual(2.5, c.weighted);
    const b = try Limits.init(0x1p20, 0x1p20, 0x1p50, 0.125, 0.5, 64, 2);
    try std.testing.expectEqual(4, b.q);
    try std.testing.expectEqual(2, b.b);
    try std.testing.expectEqual(1, b.k);
    try std.testing.expectApproxEqAbs(2 + 2 * @log2(@as(f64, 65)), b.log_signed_products, 1e-10);
    try std.testing.expect(b.finite_error_log < -4 and b.arch_cover_lower > 0);
}
test "two independent cutoffs, including mixed words" {
    const a = std.testing.allocator;
    var t = try Tensor(i64).fromSlice(a, &.{1}, &.{3});
    defer t.deinit();
    var y = try Tensor(i64).fromSlice(a, &.{1}, &.{5});
    defer y.deinit();
    var v = try Tensor(i64).fromSlice(a, &.{1}, &.{2});
    defer v.deinit();
    var u = try correctedPower(i64, a, t, y, 3, 1);
    defer u.deinit();
    try std.testing.expectEqual(27 + 3 * 9 * 2, u.data[0]);
    var z = try selectedPower(i64, a, t, y, v, 3, 1);
    defer z.deinit();
    try std.testing.expectEqual(8 + 3 * 4 * 1 + 3 * 4 * 2 + 6 * 2 * 1 * 2, z.data[0]);
    var full = try selectedPower(i64, a, t, y, v, 3, 3);
    defer full.deinit();
    try std.testing.expectEqual(125, full.data[0]);
}
test "trace for Q(sqrt 2), divisible part exact, complex residual measured" {
    const K = nf.NumberField(&.{ -2, 0 });
    const roots = try K.embeddings(.{ .init(@sqrt(@as(f64, 2)), 0), .init(-@sqrt(@as(f64, 2)), 0) }, 1e-12);
    const a = std.testing.allocator;
    const Tr = Transfer(K);
    var x = try Tensor(Q).fromSlice(a, &.{2}, &.{ Q.one, Q.zero });
    defer x.deinit();
    var t = try Tr.include(a, x);
    defer t.deinit();
    var v = try Tr.embed(a, t, roots.roots[1]);
    defer v.deinit();
    const xi = try K.int(100).sub(try K.generator.mul(K.int(70)));
    const selected = [_]Selected{.{ .embedding = 1, .approximation = v }};
    var d = try Tr.archimedean(a, roots, x, x, t, xi, &selected, 2, 1, 3);
    defer d.deinit();
    try std.testing.expectEqual(Q.int(200), d.g.data[0]);
    try std.testing.expectApproxEqAbs(@abs(1 - (try xi.at(roots.roots[0])).re), try d.l.norm(), 1e-12);
    try std.testing.expect((try d.l.norm()) < 0.006);
    try std.testing.expectError(error.NotDivisible, Tr.archimedean(a, roots, x, null, t, K.one, &selected, 2, 1, 3));
}
test "finite place correction lifts only the scalars, including the prime 2" {
    const a = std.testing.allocator;
    const K = nf.NumberField(&.{0});
    const Tr = Transfer(K);
    var f = try Family(Q, 1).init(a, &.{1});
    defer f.deinit();
    try f.addValues(.{0}, &.{try Q.init(1, 4)});
    try f.addValues(.{1}, &.{Q.one});
    var c = try localCorrection(1, a, f, .{Q.int(21)}, Q.one, Q.one, 2, 2);
    defer c.deinit();
    var m = try Tr.include(a, c);
    defer m.deinit();
    var evaluated = try f.evaluate(a, .{Q.int(21)});
    defer evaluated.deinit();
    var u = try Tr.include(a, evaluated);
    defer u.deinit();
    var x = try Tensor(Q).fromSlice(a, &.{1}, &.{Q.int(21)});
    defer x.deinit();
    var d = try Tr.correctedTrace(a, x, u, K.one, &.{m}, 2);
    defer d.deinit();
    try std.testing.expectEqual(Q.int(16), d.g.data[0]);
    try std.testing.expectEqual(try Q.init(21, 4), d.z.data[0]);
    try std.testing.expectEqual(try Q.init(-1, 4), d.l.data[0]);
    try std.testing.expectError(error.NotDivisible, Tr.correctedTrace(a, x, u, K.one, &.{}, 2));
}

const ideals = @import("ideal.zig");

/// Archimedean restriction on each individual scalar in (16.12).
/// List all embeddings, counting both members of a conjugate pair.
pub fn LiftBounds(comptime K: type) type {
    return struct {
        embeddings: K.Embeddings,
        radii: [K.degree]f64,
        window: usize,
    };
}

/// m a_v for the reduced numerator in (16.11), with m=2^q. The
/// intersection uses the *joint* denominator, even for coefficients
/// that share some, but not all, of their denominator primes.
pub fn correctionIdeal(comptime K: type, comptime n: usize, order: K.Order, poly: Family(K, n), q: u32) !ideals.Lattice(K) {
    if (q == 0) return error.InvalidParameter;
    try order.validate();
    const L = ideals.Lattice(K);
    var joint = try L.fromOrder(order);
    for (poly.terms.items) |t| {
        const den = try order.denominator(t.value.data);
        joint = try joint.intersection(try L.fromBasis(den.basis));
    }
    return joint.scale(try alg.Ops(K).pow(K.int(2), q));
}

/// Form M_v at a specified prime of K. The point is a K-valued local
/// representative and chart_den is d(a)^D. Only monomial scalars are
/// lifted. With null bounds no archimedean size assertion is made.
pub fn localFieldCorrection(comptime K: type, comptime n: usize, a: Allocator, poly: Family(K, n), point: [n]K, chart_den: K, xi: K, place: ideals.Place(K), q: u32, bounds: ?LiftBounds(K)) !Tensor(K) {
    const scalar = try xi.div(chart_den);
    const b = try correctionIdeal(K, n, place.order, poly, q);
    const level = try place.idealValuation(b);
    var out = try Tensor(K).init(a, poly.dims);
    errdefer out.deinit();
    for (poly.terms.items) |t| {
        const target = try scalar.mul(try Family(K, n).monomial(t.exp, point));
        const ball = ideals.Place(K).Ball{ .place = place, .center = target, .level = level };
        const coset = try ideals.finiteCoset(K, place.order, b, &.{ball});
        if (!coset.ideal.eql(b)) return error.InvalidWitness;
        const lift = if (bounds) |s| try ideals.search(K, a, coset, s.embeddings, @splat(C.init(0, 0)), s.radii, s.window) else coset.origin;
        if (!try ball.contains(lift)) return error.InvalidWitness;
        for (out.data, t.value.data) |*dst, c| dst.* = try dst.add(try lift.mul(c));
    }
    return out;
}

test "local lifts at split primes, with archimedean bounds and a divisible trace" {
    const t = std.testing;
    const a = t.allocator;
    const K = nf.NumberField(&.{ 1, 0 });
    const Tr = Transfer(K);
    const O = K.Order.power;
    const unit = try ideals.Lattice(K).fromOrder(O);
    const v = try ideals.Place(K).init(O, try unit.scale(try K.int(2).add(K.generator)), 5);
    const w = try ideals.Place(K).init(O, try unit.scale(try K.int(2).sub(K.generator)), 5);
    var f = try Family(K, 1).init(a, &.{2});
    defer f.deinit();
    const half = try K.one.div(K.int(2));
    try f.addValues(.{0}, &.{ half, K.zero });
    try f.addValues(.{1}, &.{ K.zero, try K.generator.mul(half) });
    try t.expect((try correctionIdeal(K, 1, O, f, 2)).eql(try unit.scale(K.int(8))));
    const point = [1]K{try K.one.div(K.int(5))};
    const xi = K.int(8);
    var u = try f.evaluate(a, point);
    defer u.deinit();
    const bounds = LiftBounds(K){
        .embeddings = try K.embeddings(.{ .init(0, 1), .init(0, -1) }, 0),
        .radii = .{ 6, 6 },
        .window = 2,
    };
    var mv = try localFieldCorrection(K, 1, a, f, point, K.one, xi, v, 2, bounds);
    defer mv.deinit();
    var mw = try localFieldCorrection(K, 1, a, f, point, K.one, xi, w, 2, bounds);
    defer mw.deinit();
    for (mv.data, mw.data, u.data) |x, y, z| {
        const target = try xi.mul(z);
        try t.expect(try (ideals.Place(K).Ball{ .place = v, .center = target, .level = 0 }).contains(x));
        try t.expect(try (ideals.Place(K).Ball{ .place = w, .center = target, .level = 0 }).contains(y));
        try t.expect(try (ideals.Place(K).Ball{ .place = w, .center = K.zero, .level = 0 }).contains(x));
        try t.expect(try (ideals.Place(K).Ball{ .place = v, .center = K.zero, .level = 0 }).contains(y));
        try t.expect(try O.contains(try (try (try target.sub(x)).sub(y)).div(K.int(4))));
    }
    var x = try Tensor(Q).fromSlice(a, &.{2}, &.{ Q.int(1), Q.int(-1) });
    defer x.deinit();
    var d = try Tr.correctedTrace(a, x, u, xi, &.{ mv, mw }, 2);
    defer d.deinit();
    for (x.data, d.g.data, d.z.data, d.l.data) |entry, g, z, l| {
        try t.expect(g.multiple(2, 2));
        try t.expect(entry.eql(try (try g.add(z)).add(l)));
    }
    try t.expectError(error.NotDivisible, Tr.correctedTrace(a, x, u, xi, &.{mv}, 2));
}

test "ramification at two also changes the local modulus of a coefficient" {
    const t = std.testing;
    const K = nf.NumberField(&.{ 1, 0 });
    const O = K.Order.power;
    const pi = try K.one.add(K.generator);
    const v = try ideals.Place(K).init(O, try (try ideals.Lattice(K).fromOrder(O)).scale(pi), 2);
    var f = try Family(K, 1).init(t.allocator, &.{1});
    defer f.deinit();
    try f.addValues(.{1}, &.{try K.one.div(pi)});
    try t.expectEqual(5, try v.idealValuation(try correctionIdeal(K, 1, O, f, 2)));
    const point = [1]K{try K.one.div(K.int(2))};
    var m = try localFieldCorrection(K, 1, t.allocator, f, point, K.int(2), K.int(3), v, 2, null);
    defer m.deinit();
    const expected = try K.int(3).div(try K.int(4).mul(pi));
    try t.expect(try O.contains(try (try m.data[0].sub(expected)).div(K.int(4))));
    const no_fit = LiftBounds(K){ .embeddings = try K.embeddings(.{ .init(0, 1), .init(0, -1) }, 0), .radii = .{ 0.1, 0.1 }, .window = 1 };
    try t.expectError(error.SearchExhausted, localFieldCorrection(K, 1, t.allocator, f, point, K.int(2), K.int(3), v, 2, no_fit));
}
