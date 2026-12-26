//! Enclosed archimedean transfer in §16.4, §16.5 and §16.9.
//! Exact field arithmetic for the trace and rational disks for the
//! embeddings keep the residual check independent of floating-point roots.
const std = @import("std");
const Allocator = std.mem.Allocator;
const alg = @import("algebra.zig");
const Q = alg.Rational;
const nf = @import("number_field.zig");
const Tensor = @import("tensor.zig").Tensor;
const local = @import("local_cover.zig");
const Disk = local.Disk;
const tr = @import("transfer.zig");

const Gaussian = nf.NumberField(&.{ 1, 0 });
const V = Tensor(Q);
const D = Tensor(Disk);

fn squared(value: D) !Q {
    var sum = Q.zero;
    for (value.data) |x| sum = try sum.add(try x.squaredUpper());
    return sum;
}

fn distanceSquared(x: D, y: D) !Q {
    if (!x.sameShape(y)) return error.InvalidShape;
    var sum = Q.zero;
    for (x.data, y.data) |u, v| sum = try sum.add(try (try u.sub(v)).squaredUpper());
    return sum;
}

pub fn ArchTransfer(comptime K: type) type {
    const n = K.degree;
    const T = Tensor(K);
    const Tr = tr.Transfer(K);
    const Problem = local.Problem(K);
    return struct {
        const Self = @This();
        pub const Selected = struct {
            /// Tolerance on |σ(ξ)| at this embedding.
            radius: Q,
            /// A Gaussian rational tensor representing V.
            approximation: Tensor(Gaussian),
        };

        multiplier: tr.Multiplier(K),
        menu: tr.Menu,
        /// Give both members of each selected conjugate pair.
        selected: [n]?Selected,

        pub const Bounds = struct {
            /// Rational upper bounds on squared Frobenius norms.
            special: Q,
            selected: Q,
            residual: Q,

            /// Inputs are ordinary radii, before squaring.
            pub fn require(b: Bounds, special: Q, selected: Q, residual: Q) !void {
                for ([_]Q{ special, selected, residual }) |r| if (r.den <= 0 or r.num < 0) return error.InvalidRadius;
                if (b.special.order(try special.mul(special)) == .gt) return error.SpecialPrecision;
                if (b.selected.order(try selected.mul(selected)) == .gt) return error.SelectedPrecision;
                if (b.residual.order(try residual.mul(residual)) == .gt) return error.ResidualPrecision;
            }
        };

        pub const Result = struct {
            multiplier: Problem.Witness,
            decomposition: tr.Decomposition(Disk),
            bounds: Bounds,

            pub fn deinit(r: *Result) void {
                r.decomposition.deinit();
                r.* = undefined;
            }
        };

        fn choice(s: Self, u: T) !Problem {
            var radii: [n]?Q = @splat(null);
            for (s.selected, s.multiplier.roots, 0..) |selection, root, i| if (selection) |v| {
                radii[i] = v.radius;
                const partner = try root.conj();
                if (partner.eql(root)) continue;
                for (s.selected, s.multiplier.roots) |other, other_root| {
                    if (!other_root.eql(partner)) continue;
                    const w = other orelse return error.InvalidConjugate;
                    if (!v.approximation.sameShape(w.approximation)) return error.InvalidShape;
                    for (v.approximation.data, w.approximation.data) |x, y| {
                        if (!x.coeff[0].eql(y.coeff[0]) or !(try x.coeff[1].neg()).eql(y.coeff[1])) return error.InvalidConjugate;
                    }
                    break;
                } else return error.InvalidConjugate;
            };
            return s.multiplier.arch(u.data, 1, radii);
        }

        fn power(s: Self, a: Allocator, x: V, y: ?V, source: T) !T {
            try s.menu.validate();
            if (s.menu.t == 0 or s.menu.corrected != (y != null)) return error.InvalidTarget;
            if (!std.mem.eql(usize, x.dims, source.dims)) return error.InvalidShape;
            for (x.data) |v| if (v.den != 1) return error.NonIntegral;
            if (y) |target| {
                if (!target.sameShape(x)) return error.InvalidShape;
                for (target.data, x.data) |v, w| {
                    if (v.den != 1) return error.NonIntegral;
                    if (!(try v.sub(w)).multiple(2, s.multiplier.q)) return error.NotCongruent;
                }
            }
            var target = if (y) |v| try Tr.include(a, v) else null;
            defer if (target) |*v| v.deinit();
            return tr.correctedPower(K, a, source, target, s.menu.t, s.menu.k);
        }

        fn image(a: Allocator, t: T, root: Disk) !D {
            var v = try D.init(a, t.dims);
            errdefer v.deinit();
            for (t.data, v.data) |x, *y| y.* = try root.image(x);
            return v;
        }

        fn rational(a: Allocator, t: V) !D {
            const v = try D.init(a, t.dims);
            for (t.data, v.data) |x, *y| y.* = .real(x, Q.zero);
            return v;
        }

        fn gaussian(a: Allocator, t: Tensor(Gaussian)) !D {
            const v = try D.init(a, t.dims);
            for (t.data, v.data) |x, *y| y.* = .{ .center = .{ .re = x.coeff[0], .im = x.coeff[1] } };
            return v;
        }

        fn assemble(s: Self, a: Allocator, x: V, y: ?V, source: T, u: T, witness: Problem.Witness) !Result {
            const xi = witness.value;
            var integral = try u.scale(a, xi);
            defer integral.deinit();
            try s.multiplier.verifyIntegral(integral.data);
            var g = try Tr.trace(a, integral, K.one);
            errdefer g.deinit();
            var xt = try x.power(a, s.menu.t);
            defer xt.deinit();
            if (y) |target| {
                var yt = try target.power(a, s.menu.t);
                defer yt.deinit();
                for (g.data, yt.data, xt.data) |*v, b, c| v.* = try v.sub(try b.sub(c));
            }
            for (g.data) |v| if (!v.multiple(2, s.multiplier.q)) return error.NotDivisible;
            var special = try image(a, source, s.multiplier.roots[s.multiplier.special]);
            defer special.deinit();
            var goal = try rational(a, y orelse x);
            defer goal.deinit();
            var selected_error = Q.zero;
            var z = try D.init(a, xt.dims);
            errdefer z.deinit();
            for (s.selected, s.multiplier.roots) |selection, root| if (selection) |entry| {
                const c = try root.image(xi);
                var t = try image(a, source, root);
                defer t.deinit();
                var v = try gaussian(a, entry.approximation);
                defer v.deinit();
                const delta = try distanceSquared(t, v);
                if (delta.order(selected_error) == .gt) selected_error = delta;
                var zs = try tr.selectedPower(Disk, a, t, if (y == null) null else goal, v, s.menu.t, s.menu.k);
                defer zs.deinit();
                for (z.data, zs.data) |*dst, val| dst.* = try dst.sub(try c.mul(val));
            };
            var l = try D.init(a, xt.dims);
            errdefer l.deinit();
            for (l.data, xt.data, g.data, z.data) |*dst, w, h, v| dst.* = try Disk.real(try w.sub(h), Q.zero).sub(v);
            return .{
                .multiplier = witness,
                .decomposition = .{ .g = g, .z = z, .l = l },
                .bounds = .{ .special = try distanceSquared(special, goal), .selected = selected_error, .residual = try squared(l) },
            };
        }

        /// Build the adjusted divisible trace and the signed selected sum.
        /// The result encloses X^⊗t = G + Z + L entrywise.
        pub fn run(s: Self, a: Allocator, x: V, y: ?V, source: T, max_candidates: usize) !Result {
            var u = try s.power(a, x, y, source);
            defer u.deinit();
            const problem = try s.choice(u);
            const witness = try problem.solve(max_candidates);
            return s.assemble(a, x, y, source, u, witness);
        }

        pub fn verify(s: Self, a: Allocator, x: V, y: ?V, source: T, result: Result) !void {
            var u = try s.power(a, x, y, source);
            defer u.deinit();
            const problem = try s.choice(u);
            try problem.verify(result.multiplier);
            var expected = try s.assemble(a, x, y, source, u, result.multiplier);
            defer expected.deinit();
            const d = expected.decomposition;
            const actual = result.decomposition;
            if (!std.meta.eql(expected.bounds, result.bounds) or !d.g.eql(actual.g) or !d.z.eql(actual.z) or !d.l.eql(actual.l)) return error.InvalidDecomposition;
        }
    };
}

test "real quadratic trace, ordinary and congruent variants and measured errors" {
    const check = std.testing;
    const a = check.allocator;
    const K = nf.NumberField(&.{ -2, 0 });
    const r = try Q.init(1, 10000);
    const root = try Q.init(1414213562, 1000000000);
    var source = try Tensor(K).fromSlice(a, &.{2}, &.{ K.one, K.zero });
    defer source.deinit();
    var x = try V.fromSlice(a, &.{2}, &.{ Q.one, Q.zero });
    defer x.deinit();
    var v = try Tensor(Gaussian).fromSlice(a, &.{2}, &.{ Gaussian.one, Gaussian.zero });
    defer v.deinit();
    var s = ArchTransfer(K){
        .multiplier = .{ .order = K.Order.power, .roots = .{ .real(root, r), .real(try root.neg(), r) }, .special = 0, .radius = try Q.init(1, 16), .q = 2 },
        .menu = .{ .t = 2, .k = 0, .corrected = false },
        .selected = .{ null, .{ .radius = Q.int(64), .approximation = v } },
    };
    var ordinary = try s.run(a, x, null, source, 2000);
    defer ordinary.deinit();
    try s.verify(a, x, null, source, ordinary);
    try ordinary.bounds.require(Q.zero, Q.zero, try Q.init(1, 30));
    try check.expectError(error.ResidualPrecision, ordinary.bounds.require(Q.zero, Q.zero, try Q.init(1, 40)));
    try check.expect(ordinary.decomposition.l.data[0].radius.num > 0);
    try check.expectEqual(Q.int(-32), ordinary.decomposition.g.data[0]);
    ordinary.decomposition.z.data[0] = Disk.zero;
    try check.expectError(error.InvalidDecomposition, s.verify(a, x, null, source, ordinary));
    var y = try V.fromSlice(a, &.{2}, &.{ Q.int(5), Q.zero });
    defer y.deinit();
    source.data[0] = K.int(5);
    v.data[0] = Gaussian.int(5);
    s.menu = .{ .t = 3, .k = 1, .corrected = true };
    var congruent = try s.run(a, x, y, source, 2000);
    defer congruent.deinit();
    try s.verify(a, x, y, source, congruent);
    try check.expectEqual(Q.int(-32 * 125 - 124), congruent.decomposition.g.data[0]);
    try congruent.bounds.require(Q.zero, Q.zero, Q.int(4));
    y.data[0] = Q.int(4);
    try check.expectError(error.NotCongruent, s.run(a, x, y, source, 2000));
    try check.expectError(error.InvalidTarget, s.run(a, x, null, source, 2000));
}

test "selected conjugate pair in a real cubic field" {
    const check = std.testing;
    const a = check.allocator;
    const K = nf.NumberField(&.{ -2, 0, 0 });
    const r = try Q.init(1, 20);
    const root = Disk{ .center = .{ .re = try Q.init(-62996, 100000), .im = try Q.init(109112, 100000) }, .radius = r };
    var source = try Tensor(K).fromSlice(a, &.{}, &.{K.one});
    defer source.deinit();
    var x = try V.fromSlice(a, &.{}, &.{Q.one});
    defer x.deinit();
    const eps = try Q.init(1, 16);
    const delta = try Gaussian.generator.scale(eps);
    var v = try Tensor(Gaussian).fromSlice(a, &.{}, &.{try Gaussian.one.add(delta)});
    defer v.deinit();
    var w = try Tensor(Gaussian).fromSlice(a, &.{}, &.{try Gaussian.one.sub(delta)});
    defer w.deinit();
    var s = ArchTransfer(K){
        .multiplier = .{ .order = K.Order.power, .roots = .{ .real(try Q.init(125992, 100000), r), root, try root.conj() }, .special = 0, .radius = try Q.init(3, 4), .q = 1 },
        .menu = .{ .t = 1, .k = 0, .corrected = false },
        .selected = .{ null, .{ .radius = Q.int(6), .approximation = v }, .{ .radius = Q.int(6), .approximation = w } },
    };
    var result = try s.run(a, x, null, source, 2000);
    defer result.deinit();
    try s.verify(a, x, null, source, result);
    try check.expectEqual(try Q.init(1, 256), result.bounds.selected);
    try check.expectEqual(Q.zero, result.decomposition.z.data[0].center.im);
    try check.expectError(error.SelectedPrecision, result.bounds.require(Q.zero, Q.zero, Q.int(10)));
    s.selected[1].?.approximation = w;
    try check.expectError(error.InvalidConjugate, s.run(a, x, null, source, 100));
}
