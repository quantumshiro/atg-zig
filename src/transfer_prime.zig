//! Finite-prime transfer, §16.7–9. Local representatives and sample
//! points here lie in the supplied field. The Lean theorem also allows
//! arbitrary points in the local completions and measurable sample sets.
const std = @import("std");
const Allocator = std.mem.Allocator;
const alg = @import("algebra.zig");
const Q = alg.Rational;
const nf = @import("number_field.zig");
const ideal = @import("ideal.zig");
const local = @import("local_cover.zig");
const Tensor = @import("tensor.zig").Tensor;
const Family = @import("polynomial.zig").Family;
const tr = @import("transfer.zig");

pub fn PrimeTransfer(comptime K: type, comptime n: usize, comptime m: usize) type {
    const H = tr.Chart(K, n, m);
    const T = Tensor(K);
    const P = ideal.Place(K);
    const L = ideal.Lattice(K);
    const F = Family(K, n + 1);
    const Problem = local.Problem(K);
    const V = Tensor(Q);
    return struct {
        const Self = @This();
        chart: H,
        multiplier: tr.Multiplier(K),
        t: u32,
        Qbits: u32,

        pub const At = struct {
            place: P,
            point: H.Point,
            family: Family(K, m),
            /// By default choose the least integral archimedean radius
            /// meeting the sufficient covering inequality for the coset.
            lift_radius: ?Q = null,
        };

        pub const Correction = struct {
            reduced: H.Reduced,
            /// u_μ, in the term order of reduced.numerator.
            scalars: []K,
            radius: Q,
            value: T,

            pub fn deinit(c: *Correction) void {
                c.value.allocator.free(c.scalars);
                c.value.deinit();
                c.reduced.deinit();
                c.* = undefined;
            }
        };

        const LiftData = struct {
            ideal: L,
            level: i32,
            radius: Q,
            factor: K,

            fn problem(d: LiftData, s: Self, at: At, exp: H.Exponent, storage: *[1]P.Ball) !Problem {
                storage[0] = .{
                    .place = at.place,
                    .center = try d.factor.mul(try F.monomial(exp, at.point)),
                    .level = d.level,
                };
                return .{
                    .order = s.multiplier.order,
                    .roots = s.multiplier.roots,
                    .targets = @splat(.real(Q.zero, d.radius)),
                    .base = d.ideal,
                    .finite = storage,
                };
            }
        };

        fn data(s: Self, at: At, xi: K, reduced: H.Reduced) !LiftData {
            const order = s.multiplier.order;
            const checked = try P.init(at.place.order, at.place.ideal, at.place.p);
            if (checked.e != at.place.e or checked.f != at.place.f) return error.InvalidPlace;
            if (!(try L.fromOrder(order)).eql(try L.fromOrder(at.place.order))) return error.OrderMismatch;
            const joint = try tr.correctionIdeal(K, n + 1, order, reduced.numerator, s.multiplier.q);
            const level = try at.place.idealValuation(joint);
            const factor = try xi.div(try reduced.scaleAt(s.chart, at.point));
            const probe = Problem{ .order = order, .roots = s.multiplier.roots, .targets = @splat(.real(Q.zero, Q.one)), .base = joint };
            const threshold = try probe.threshold();
            const radius = at.lift_radius orelse try tr.coveringRadius(threshold.required, K.degree);
            if (radius.den <= 0 or radius.num <= 0) return error.InvalidRadius;
            return .{ .ideal = joint, .level = level, .radius = radius, .factor = factor };
        }

        fn accumulate(value: T, term: T, multiplier: K) !void {
            if (!value.sameShape(term)) return error.InvalidShape;
            for (value.data, term.data) |*v, x| v.* = try v.add(try multiplier.mul(x));
        }

        /// Clear the denominator and lift each monomial scalar into a
        /// translate of 2^q times the joint coefficient denominator.
        pub fn correction(s: Self, a: Allocator, at: At, xi: K, max_candidates: usize) !Correction {
            if (s.t == 0) return error.InvalidParameter;
            var reduced = try s.chart.reduce(a, at.family, s.t);
            errdefer reduced.deinit();
            const d = try s.data(at, xi, reduced);
            const terms = reduced.numerator.terms.items;
            const scalars = try a.alloc(K, terms.len);
            errdefer a.free(scalars);
            var value = try T.init(a, reduced.numerator.dims);
            errdefer value.deinit();
            for (scalars, terms) |*u, term| {
                var storage: [1]P.Ball = undefined;
                const problem = try d.problem(s, at, term.exp, &storage);
                const w = try problem.solve(max_candidates);
                if (!w.coset.ideal.eql(d.ideal)) return error.InvalidWitness;
                u.* = w.value;
                try accumulate(value, term.value, u.*);
            }
            return .{ .reduced = reduced, .scalars = scalars, .radius = d.radius, .value = value };
        }

        pub fn verifyCorrection(s: Self, a: Allocator, at: At, xi: K, c: Correction) !void {
            if (c.reduced.power != s.t or !try c.reduced.verify(a, s.chart, at.family)) return error.InvalidReduction;
            const d = try s.data(at, xi, c.reduced);
            const terms = c.reduced.numerator.terms.items;
            if (c.scalars.len != terms.len or !c.radius.eql(d.radius)) return error.InvalidCorrection;
            var expected = try T.init(a, c.reduced.numerator.dims);
            defer expected.deinit();
            for (c.scalars, terms) |u, term| {
                var storage: [1]P.Ball = undefined;
                const problem = try d.problem(s, at, term.exp, &storage);
                try problem.verifyValue(u);
                try accumulate(expected, term.value, u);
            }
            if (!c.value.eql(expected)) return error.InvalidCorrection;
        }

        pub const Expansion = struct {
            plan: H.Recovery,
            /// M_v = ∑ⱼ weights[j] Fᵥ(pointⱼ)^⊗t.
            weights: []K,

            pub fn deinit(e: *Expansion) void {
                e.plan.grid.allocator.free(e.weights);
                e.plan.deinit();
                e.* = undefined;
            }

            /// Use exact or substituted samples, unpowered, in grid order.
            pub fn evaluate(e: Expansion, a: Allocator, samples: []const T) !T {
                if (samples.len == 0 or samples.len != e.weights.len) return error.InvalidShape;
                var value: ?T = null;
                errdefer if (value) |*v| v.deinit();
                for (samples, e.weights) |sample, w| {
                    if (!samples[0].sameShape(sample)) return error.InvalidShape;
                    var term = try sample.power(a, e.plan.power);
                    defer term.deinit();
                    if (value == null) value = try T.init(a, term.dims);
                    try accumulate(value.?, term, w);
                }
                return value.?;
            }

            pub fn verify(e: Expansion, a: Allocator, samples: []const T, c: Correction) !void {
                if (!try e.plan.verifySamples(a, c.reduced, samples)) return error.InvalidSamples;
                var v = try e.evaluate(a, samples);
                defer v.deinit();
                if (!c.value.eql(v)) return error.InvalidExpansion;
            }
        };

        /// Combine all coefficient-recovery rows with their scalar lifts.
        /// The result is one weight per point, even if a fiber has several
        /// nonzero b-coefficients.
        pub fn expansion(s: Self, a: Allocator, c: Correction, candidates: []const H.Point) !Expansion {
            if (c.reduced.power != s.t or c.scalars.len != c.reduced.numerator.terms.items.len) return error.InvalidCorrection;
            var plan = try s.chart.recovery(a, c.reduced, candidates);
            errdefer plan.deinit();
            const weights = try a.alloc(K, plan.grid.points.len);
            errdefer a.free(weights);
            @memset(weights, K.zero);
            for (c.reduced.numerator.terms.items, c.scalars) |term, u| {
                const row = try plan.weights(a, term.exp);
                defer a.free(row);
                if (!try plan.verifyRow(a, term.exp, row)) return error.InvalidRecovery;
                for (weights, row) |*w, z| w.* = try w.add(try u.mul(z));
            }
            return .{ .plan = plan, .weights = weights };
        }

        /// Exact local check before taking powers. No floating-point logs
        /// are used at an inert, split or ramified place.
        pub fn verifyApproximation(s: Self, a: Allocator, source: T, at: At) !void {
            var value = try at.family.evaluate(a, try s.chart.coordinates(at.point));
            defer value.deinit();
            if (!source.sameShape(value)) return error.InvalidShape;
            const level = try tr.levelForBits(at.place.p, at.place.e, -@as(i64, s.Qbits), 1);
            for (source.data, value.data) |x, y| {
                const v = try at.place.valuation(try x.sub(y)) orelse continue;
                if (v < level) return error.LocalPrecision;
            }
        }

        pub const Result = struct {
            multiplier: Problem.Witness,
            corrections: []Correction,
            decomposition: tr.Decomposition(Q),

            pub fn deinit(result: *Result) void {
                const a = result.decomposition.g.allocator;
                for (result.corrections) |*c| c.deinit();
                a.free(result.corrections);
                result.decomposition.deinit();
                result.* = undefined;
            }
        };

        fn choose(s: Self, x: V, source: T, loci: []const At, u: T) !tr.Multiplier(K).Finite {
            if (!std.mem.eql(usize, x.dims, source.dims)) return error.InvalidShape;
            if (s.t == 0 or s.Qbits == 0) return error.InvalidParameter;
            for (x.data) |v| if (v.den != 1) return error.NonIntegral;
            if (loci.len > K.degree) return error.TooManyPlaces;
            var places: [K.degree]P = undefined;
            for (loci, places[0..loci.len]) |at, *v| v.* = at.place;
            return s.multiplier.prime(u.data, 1, places[0..loci.len], s.Qbits);
        }

        fn assemble(s: Self, a: Allocator, x: V, source: T, u: T, loci: []const At, xi: K, corrections: []const Correction) !tr.Decomposition(Q) {
            if (corrections.len != loci.len or loci.len > K.degree) return error.InvalidShape;
            var difference = try u.scale(a, xi);
            defer difference.deinit();
            const step = try s.multiplier.modulus();
            var tensors: [K.degree]T = undefined;
            for (loci, corrections, tensors[0..loci.len]) |at, c, *tensor| {
                try s.verifyApproximation(a, source, at);
                if (!u.sameShape(c.value)) return error.InvalidShape;
                tensor.* = c.value;
                const h = (try at.place.valuation(step)).?;
                for (u.data, c.value.data, difference.data) |v, y, *dst| {
                    const target = try xi.mul(v);
                    const ord = try at.place.valuation(try target.sub(y));
                    if (ord != null and ord.? < h) return error.LocalCongruence;
                    dst.* = try dst.sub(y);
                }
            }
            // This checks all primes simultaneously. A divisible trace
            // alone could hide an entrywise failure through cancellation.
            try s.multiplier.verifyIntegral(difference.data);
            var target = try x.power(a, s.t);
            defer target.deinit();
            return tr.Transfer(K).correctedTrace(a, target, u, xi, tensors[0..loci.len], s.multiplier.q);
        }

        /// Build X^⊗t = G + Z + L. G is divisible by 2^q in ℤ,
        /// Z = ∑ Tr(Mᵥ), L = X^⊗t − Tr(ξU) exactly in ℚ.
        /// max_candidates is the search budget for each covering problem.
        pub fn run(s: Self, a: Allocator, x: V, source: T, loci: []const At, max_candidates: usize) !Result {
            var u = try source.power(a, s.t);
            defer u.deinit();
            const problem = try s.choose(x, source, loci, u);
            const witness = try problem.problem().solve(max_candidates);
            const corrections = try a.alloc(Correction, loci.len);
            errdefer a.free(corrections);
            var done: usize = 0;
            errdefer for (corrections[0..done]) |*c| c.deinit();
            for (loci, corrections) |at, *c| {
                c.* = try s.correction(a, at, witness.value, max_candidates);
                done += 1;
            }
            const d = try s.assemble(a, x, source, u, loci, witness.value, corrections);
            return .{ .multiplier = witness, .corrections = corrections, .decomposition = d };
        }

        /// Replay every identity from the supplied witnesses. Neither
        /// the original search order nor the search budget is needed.
        pub fn verify(s: Self, a: Allocator, x: V, source: T, loci: []const At, result: Result) !void {
            var u = try source.power(a, s.t);
            defer u.deinit();
            const problem = try s.choose(x, source, loci, u);
            try problem.problem().verify(result.multiplier);
            const xi = result.multiplier.value;
            if (result.corrections.len != loci.len) return error.InvalidShape;
            for (loci, result.corrections) |at, c| try s.verifyCorrection(a, at, xi, c);
            var d = try s.assemble(a, x, source, u, loci, xi, result.corrections);
            defer d.deinit();
            const actual = result.decomposition;
            if (!actual.g.eql(d.g) or !actual.z.eql(d.z) or !actual.l.eql(d.l)) return error.InvalidDecomposition;
        }
    };
}

test "full transfer at two from a monic chart through the corrected trace" {
    const check = std.testing;
    const a = check.allocator;
    const K = nf.NumberField(&.{0});
    const Pipeline = PrimeTransfer(K, 1, 1);
    const order = K.Order.power;
    const unit = try ideal.Lattice(K).fromOrder(order);
    const v = try ideal.Place(K).init(order, try unit.scale(K.int(2)), 2);
    const pipeline = Pipeline{
        .chart = .{
            .degree = 2,
            .rhs = &.{.{ .exp = .{ 0, 1 }, .value = K.one }},
            .denominator = &.{ .{ .exp = .{ 0, 0 }, .value = K.one }, .{ .exp = .{ 0, 1 }, .value = K.one } },
            .numerator = .{&.{.{ .exp = .{ 1, 0 }, .value = K.one }}},
        },
        .multiplier = .{ .order = order, .roots = .{.real(Q.zero, Q.zero)}, .special = 0, .radius = try Q.init(1, 16), .q = 2 },
        .t = 2,
        .Qbits = 18,
    };
    var f = try Family(K, 1).init(a, &.{1});
    defer f.deinit();
    try f.addValues(.{1}, &.{K.int(5)});
    try f.addValues(.{0}, &.{K.one});
    const at = Pipeline.At{ .family = f, .point = .{ K.int(2), K.int(4) }, .place = v };
    var x = try Tensor(Q).fromSlice(a, &.{1}, &.{Q.int(3)});
    defer x.deinit();
    var source = try Tensor(K).fromSlice(a, &.{1}, &.{K.int(3)});
    defer source.deinit();
    var result = try pipeline.run(a, x, source, &.{at}, 10);
    defer result.deinit();
    try pipeline.verify(a, x, source, &.{at}, result);
    try check.expectEqual(K.one, result.multiplier.value);
    try check.expect(result.multiplier.threshold.sufficient());
    const d = result.decomposition;
    try check.expectEqual(Q.zero, d.l.data[0]);
    try check.expect(d.g.data[0].num != 0 and d.g.data[0].multiple(2, 2));
    try check.expectEqual(Q.int(9), try d.g.data[0].add(d.z.data[0]));
    const correction = result.corrections[0];
    try check.expectEqual(Q.int(4), correction.radius);
    try check.expectEqual(5, correction.scalars.len);
    const points = [_][2]K{
        .{ K.one, K.one },        .{ K.int(-1), K.one },   .{ K.int(2), K.int(4) },
        .{ K.int(-2), K.int(4) }, .{ K.int(3), K.int(9) }, .{ K.int(-3), K.int(9) },
    };
    var expansion = try pipeline.expansion(a, correction, &points);
    defer expansion.deinit();
    var samples: [6]Tensor(K) = undefined;
    var used: usize = 0;
    defer for (samples[0..used]) |*sample| sample.deinit();
    for (expansion.plan.grid.points, &samples) |point, *sample| {
        sample.* = try f.evaluate(a, try pipeline.chart.coordinates(point));
        used += 1;
    }
    try expansion.verify(a, &samples, correction);
    expansion.weights[0] = try expansion.weights[0].add(K.one);
    try check.expectError(error.InvalidExpansion, expansion.verify(a, &samples, correction));
    samples[0].data[0] = K.zero;
    try check.expectError(error.InvalidSamples, expansion.verify(a, &samples, correction));
    source.data[0] = K.int(3 + (1 << 18));
    try pipeline.verifyApproximation(a, source, at);
    source.data[0] = K.int(3 + (1 << 17));
    try check.expectError(error.LocalPrecision, pipeline.run(a, x, source, &.{at}, 20));
    source.data[0] = K.int(3);
    result.decomposition.g.data[0] = Q.one;
    try check.expectError(error.InvalidDecomposition, pipeline.verify(a, x, source, &.{at}, result));
    correction.scalars[0] = try correction.scalars[0].add(K.one);
    try check.expectError(error.InvalidWitness, pipeline.verify(a, x, source, &.{at}, result));
}

test "two split primes have independent lifts and one integral global difference" {
    const check = std.testing;
    const a = check.allocator;
    const K = nf.NumberField(&.{ 1, 0 });
    const order = K.Order.power;
    const unit = try ideal.Lattice(K).fromOrder(order);
    const i = K.generator;
    const v = try ideal.Place(K).init(order, try unit.scale(try K.int(2).add(i)), 5);
    const w = try ideal.Place(K).init(order, try unit.scale(try K.int(2).sub(i)), 5);
    const root = local.Disk{ .center = .{ .re = Q.zero, .im = Q.one } };
    const Pipeline = PrimeTransfer(K, 0, 1);
    const s = Pipeline{
        .chart = .{ .degree = 2, .rhs = &.{.{ .exp = .{0}, .value = K.int(-1) }}, .denominator = &.{.{ .exp = .{0}, .value = K.one }}, .numerator = .{&.{.{ .exp = .{1}, .value = K.one }}} },
        .multiplier = .{ .order = order, .roots = .{ root, try root.conj() }, .special = 0, .radius = try Q.init(1, 16), .q = 2 },
        .t = 2,
        .Qbits = 28,
    };
    var f = try Family(K, 1).init(a, &.{2});
    defer f.deinit();
    try f.addValues(.{1}, &.{ K.one, K.zero });
    try f.addValues(.{0}, &.{ K.int(2), K.one });
    const places = [_]Pipeline.At{ .{ .family = f, .point = .{i}, .place = v }, .{ .family = f, .point = .{i}, .place = w } };
    var target = try Tensor(Q).fromSlice(a, &.{2}, &.{ Q.int(2), Q.one });
    defer target.deinit();
    var left = try f.evaluate(a, .{i});
    defer left.deinit();
    var right = try f.evaluate(a, .{try i.neg()});
    defer right.deinit();
    var result = try s.run(a, target, left, &places, 30);
    defer result.deinit();
    try s.verify(a, target, left, &places, result);
    for (result.corrections) |c| {
        var e = try s.expansion(a, c, &.{ .{i}, .{try i.neg()} });
        defer e.deinit();
        try e.verify(a, &.{ left, right }, c);
    }
    var power = try target.power(a, 2);
    defer power.deinit();
    const d = result.decomposition;
    for (power.data, d.g.data, d.z.data, d.l.data) |x, g, z, l| {
        try check.expect(g.multiple(2, 2));
        try check.expectEqual(x, try (try g.add(z)).add(l));
    }
    result.corrections[0].value.data[0] = try result.corrections[0].value.data[0].add(K.one);
    try check.expectError(error.InvalidCorrection, s.verify(a, target, left, &places, result));
    try check.expectError(error.DuplicatePlace, s.run(a, target, left, &.{ places[0], places[0] }, 10));
}
