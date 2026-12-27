//! Closed checks emitted from the executable §§14–16 witnesses.
const std = @import("std");
const atg = @import("atg");
const Allocator = std.mem.Allocator;
const Writer = std.Io.Writer;
const Q = atg.Rational;
const K = atg.radix.Gaussian;

pub fn emit(a: Allocator, w: *Writer) !void {
    try w.writeAll(
        \\
        \\namespace Section16Check
        \\noncomputable section
        \\open AtgCheck.Transfer
        \\
    );
    try universal(a, w);
    try disks(w);
    try interpolation(a, w);
    try truncation(a, w);
    try menu(a, w);
    try arch(a, w);
    try prime(a, w);
    try w.writeAll(
        \\#print axioms AtgCheck.Transfer.Cut.universal
        \\#print axioms AtgCheck.Transfer.Products.modular
        \\#print axioms AtgCheck.Transfer.covering
        \\#print axioms AtgCheck.Transfer.PlaneLaw.lower
        \\#print axioms AtgCheck.Transfer.CutLaw.lower
        \\#print axioms AtgCheck.Transfer.Interpolation.interpolation
        \\#print axioms AtgCheck.Transfer.Power.signed
        \\#print axioms AtgCheck.Transfer.Growth.modular
        \\#print axioms AtgCheck.Transfer.Arch.plane
        \\#print axioms AtgCheck.Transfer.Arch.cut
        \\#print axioms AtgCheck.Transfer.Arch.line
        \\#print axioms AtgCheck.Transfer.Prime.arithmetic
        \\#print axioms AtgCheck.Transfer.Chart.MonicChart.plane
        \\#print axioms AtgCheck.Transfer.Chart.MonicChart.cut
        \\#print axioms AtgCheck.Transfer.Chart.MonicChart.line
        \\#print axioms AtgCheck.Transfer.LineLaw.exists_line
        \\end
        \\end Section16Check
        \\
    );
    try feedback(a, w);
}

fn universal(a: Allocator, w: *Writer) !void {
    var p = try atg.Family(i128, 2).init(a, &.{ 2, 2 });
    defer p.deinit();
    try p.addValues(.{ 0, 0 }, &.{ 1, 0, 0, 0 });
    try p.addValues(.{ 0, 1 }, &.{ 0, 1, 0, 0 });
    try p.addValues(.{ 1, 0 }, &.{ 0, 0, 1, 0 });
    try p.addValues(.{ 1, 1 }, &.{ 0, 0, 0, 1 });
    var v = try atg.Tensor(K).fromSlice(a, &.{ 2, 2 }, &.{ K.one, K.generator, K.zero, K.zero });
    defer v.deinit();
    const c = atg.polynomial.CutCertificate(2){ .phi = p, .parameters = .{ K.zero, K.generator }, .value = v, .left = &.{0}, .max_rank = 1 };
    const r = try c.verify(a, 25);
    try w.print("theorem samples : ({d}:ℕ) = (({d}+1)*{d}+1)^2 := by decide +kernel\n", .{ r.grid_points, c.max_rank, r.size.total_degree });
    try w.writeAll(
        \\open MvPolynomial
        \\def phi : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℤ) :=
        \\  !![
    );
    for (0..4) |i| {
        if (i != 0) try w.writeAll(if (i % 2 == 0) "; " else ", ");
        for (p.terms.items) |t| {
            if (t.value.data[i] == 0) continue;
            try w.print("{d}", .{t.value.data[i]});
            for (t.exp, 0..) |n, j| for (0..@as(usize, @intCast(n))) |_| try w.print(" * X {d}", .{j});
        }
    }
    try w.writeAll("]\n");
    try w.print(
        \\theorem all_assignments (z : Fin 2 → ℂ) :
        \\    (phi.map (eval₂Hom (Int.castRingHom ℂ) z)).rank ≤ {d} := by
        \\  apply AtgCheck.Transfer.Cut.universal (d:={d})
        \\
    , .{ r.largest_grid_rank.?, r.size.total_degree });
    try w.writeAll(
        \\  · intro i j
        \\    fin_cases i <;> fin_cases j <;> simp [phi]
        \\    exact (totalDegree_mul _ _).trans (by simp)
        \\  intro u
        \\  let A : Matrix (Fin 2) (Fin 1) ℚ := !![1; (u 0).val]
        \\  let B : Matrix (Fin 1) (Fin 2) ℚ := !![1, (u 1).val]
        \\  have e : phi.map (eval₂Hom (Int.castRingHom ℚ) (fun j => ((u j).val:ℚ))) = A*B := by
        \\    ext i j
        \\    fin_cases i <;> fin_cases j <;> simp [A,B,phi,Matrix.mul_apply]
        \\  rw [e]
        \\  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_width
        \\
    );
}

fn disks(w: *Writer) !void {
    const L = atg.transfer.local;
    const unit = try atg.ideal.Lattice(K).fromOrder(K.Order.power);
    const p = try atg.ideal.Place(K).init(K.Order.power, try unit.scale(try K.int(2).add(K.generator)), 5);
    const q = try atg.ideal.Place(K).init(K.Order.power, try unit.scale(try K.int(2).sub(K.generator)), 5);
    const root = L.Disk{ .center = .{ .re = Q.zero, .im = Q.one } };
    const center = L.Disk{ .center = .{ .re = Q.int(21), .im = Q.int(10) }, .radius = Q.int(20) };
    const problem = L.Problem(K){ .order = K.Order.power, .roots = .{ root, try root.conj() }, .targets = .{ center, try center.conj() }, .finite = &.{ .{ .place = p, .level = 1, .center = K.one }, .{ .place = q, .level = 1, .center = K.one } } };
    const solution = try problem.solve(10);
    try problem.verify(solution);
    const x = solution.value.coeff[0];
    const y = solution.value.coeff[1];
    if (x.den != 1 or y.den != 1) return error.NonIntegral;
    const threshold = solution.threshold;
    try w.print(
        \\def realCoord : ℤ := {d}
        \\def imagCoord : ℤ := {d}
        \\theorem residue : (realCoord-1)%5=0 ∧ imagCoord%5=0 := by decide +kernel
        \\theorem both_disks : (realCoord-21)^2+(imagCoord-10)^2 ≤ 20^2 ∧
        \\    (realCoord-21)^2+(-imagCoord+10)^2 ≤ 20^2 := by decide +kernel
        \\theorem exact_cover : ({d}:ℚ)/{d} = 2^2 * 4 * 5^2 ∧ ({d}:ℚ)/{d} = 20*20 := by norm_num
        \\
    , .{ x.num, y.num, threshold.required.num, threshold.required.den, threshold.actual.num, threshold.actual.den });
}

fn interpolation(a: Allocator, w: *Writer) !void {
    const G = atg.transfer.samples.Grid(Q, 2);
    const candidates = [_]G.Point{ .{ Q.one, Q.one }, .{ Q.int(-1), Q.one }, .{ Q.int(-2), Q.int(4) }, .{ Q.int(2), Q.int(4) } };
    var g = try G.separated(a, .{ 1, 1 }, &candidates, Q.int(4));
    defer g.deinit();
    const row = try g.weights(a, .{ 1, 1 });
    defer a.free(row);
    if (!try g.verifyRow(.{ 1, 1 }, row)) return error.InvalidRecovery;
    try w.writeAll(
        \\def chart (a b c d x y : ℚ) := a + b*x + c*y + d*x*y
        \\theorem both_sheets (a b c d : ℚ) :
        \\
    );
    for (g.points, row, 0..) |point, r, i| {
        try w.print("    ({d}/{d}:ℚ) * chart a b c d ({d}/{d}) ({d}/{d}){s}\n", .{ r.num, r.den, point[0].num, point[0].den, point[1].num, point[1].den, if (i + 1 == row.len) " = d := by" else " +" });
    }
    try w.writeAll("  unfold chart\n  ring\n");
}

fn truncation(a: Allocator, w: *Writer) !void {
    var p = try atg.Family(i128, 1).init(a, &.{1});
    defer p.deinit();
    try p.addValues(.{2}, &.{1});
    try p.addValues(.{1}, &.{-1});
    const z = K{ .coeff = .{ try Q.init(-5, 4), try Q.init(3, 8) } };
    var laurent = try atg.radix.substitute(1, a, p, .{z}, 3);
    defer laurent.deinit();
    var result = try atg.radix.truncate(a, laurent, 3);
    defer result.deinit();
    var plan = try atg.radix.Recovery.init(a, laurent, 3);
    defer plan.deinit();
    try plan.verify(laurent, 3);
    const kept = try result.value.data[0].toRational();
    const tail = try result.tail.data[0].toRational();
    try w.writeAll("def W (z : ℚ) := (0:ℚ)");
    for (laurent.terms.items) |t| try w.print(" + ({d}:ℚ) * z^({d}:ℤ)", .{ t.value.data[0], t.exp[0] });
    try w.print(
        \\
        \\def kept : ℚ := {d}/{d}
        \\def tail : ℚ := {d}/{d}
        \\theorem real_pair : W 2 = (-5/4)^2 - (3/8)^2 + 5/4 := by norm_num [W]
        \\theorem dyadic : kept + tail = W 2 := by norm_num [kept,tail,W]
        \\theorem recovery :
        \\
    , .{ kept.num, kept.den, tail.num, tail.den });
    for (plan.points, plan.weights, 0..) |x, c, i| try w.print("    ({d}/{d}:ℚ) * W ({d}/{d}){s}\n", .{ c.num, c.den, x.num, x.den, if (i + 1 == plan.weights.len) " = kept := by" else " +" });
    try w.writeAll("  norm_num [W,kept]\n");
}

fn menu(a: Allocator, w: *Writer) !void {
    const spec = atg.transfer.Menu{ .t = 3, .k = 1, .corrected = true };
    var it = try spec.iterator(a);
    defer it.deinit();
    try w.print(
        \\theorem signed_count : ({d}:ℕ) = 1 + 2*3 + 2*3 + 4*3*2 ∧
        \\    ({d}:ℕ) = 2^2 * (1+3)^2 := by decide +kernel
        \\def signedWords (x y v : Fin 3 → ℚ) := (0:ℚ)
        \\
    , .{ try spec.count(), try spec.upperBound() });
    while (it.next()) |term| {
        try w.writeAll(if (term.negative()) "    - " else "    + ");
        for (term.letters, 0..) |letter, i| {
            if (i != 0) try w.writeAll(" * ");
            const name: u8 = switch (letter.factor()) {
                .source => 'x',
                .target => 'y',
                .approximation => 'v',
            };
            try w.print("{c} {d}", .{ name, i });
        }
        try w.writeByte('\n');
    }
    try w.writeAll(
        \\theorem signed_identity (x y v : Fin 3 → ℚ) :
        \\    signedWords x y v =
        \\    let e := fun i => x i - v i
        \\    let c := fun i => y i - x i
        \\    v 0 * v 1 * v 2 +
        \\    (e 0 + c 0)*v 1*v 2 + v 0*(e 1 + c 1)*v 2 + v 0*v 1*(e 2 + c 2) +
        \\    (e 0*c 1+c 0*e 1)*v 2 + (e 0*c 2+c 0*e 2)*v 1 +
        \\    (e 1*c 2+c 1*e 2)*v 0 := by
        \\  dsimp [signedWords]
        \\  ring
        \\
    );
}

fn arch(a: Allocator, w: *Writer) !void {
    const Field = atg.NumberField(&.{ -2, 0 });
    const root = try Q.init(1414213562, 1000000000);
    const radius = try Q.init(1, 10000);
    var x = try atg.Tensor(Q).fromSlice(a, &.{}, &.{Q.one});
    defer x.deinit();
    var t = try atg.Tensor(Field).fromSlice(a, &.{}, &.{Field.one});
    defer t.deinit();
    var v = try atg.Tensor(K).fromSlice(a, &.{}, &.{K.one});
    defer v.deinit();
    const s = atg.transfer.ArchTransfer(Field){
        .multiplier = .{ .order = Field.Order.power, .roots = .{ .real(root, radius), .real(try root.neg(), radius) }, .special = 0, .radius = try Q.init(1, 16), .q = 2 },
        .menu = .{ .t = 2, .k = 0, .corrected = false },
        .selected = .{ null, .{ .radius = Q.int(64), .approximation = v } },
    };
    var solution = try s.run(a, x, null, t, 2000);
    defer solution.deinit();
    try s.verify(a, x, null, t, solution);
    const coeff = solution.multiplier.value.coeff;
    const g = solution.decomposition.g.data[0];
    const r = solution.bounds.residual;
    if (g.den != 1 or coeff[0].den != 1 or coeff[1].den != 1) return error.NonIntegral;
    try w.print(
        \\def xi (z : ℝ) := ({d}:ℝ) + ({d}:ℝ)*z
        \\theorem trace_conjugates (z : ℝ) : xi z + xi (-z) = ({d}:ℝ) := by unfold xi; ring
        \\theorem error_disk : (1 - xi (Real.sqrt 2))^2 ≤ ({d}:ℝ)/{d} := by
        \\  have lower : (141421356:ℝ)/100000000 ≤ Real.sqrt 2 := by
        \\    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
        \\    norm_num
        \\  unfold xi
        \\  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        \\
    , .{ coeff[0].num, coeff[1].num, g.num, r.num, r.den });
}

fn prime(a: Allocator, w: *Writer) !void {
    const Field = atg.NumberField(&.{0});
    const Pipeline = atg.transfer.PrimeTransfer(Field, 1, 1);
    const order = Field.Order.power;
    const unit = try atg.ideal.Lattice(Field).fromOrder(order);
    const place = try atg.ideal.Place(Field).init(order, try unit.scale(Field.int(2)), 2);
    const s = Pipeline{
        .chart = .{ .degree = 2, .rhs = &.{.{ .exp = .{ 0, 1 }, .value = Field.one }}, .denominator = &.{ .{ .exp = .{ 0, 0 }, .value = Field.one }, .{ .exp = .{ 0, 1 }, .value = Field.one } }, .numerator = .{&.{.{ .exp = .{ 1, 0 }, .value = Field.one }}} },
        .multiplier = .{ .order = order, .roots = .{.real(Q.zero, Q.zero)}, .special = 0, .radius = try Q.init(1, 16), .q = 2 },
        .t = 2,
        .Qbits = 18,
    };
    var f = try atg.Family(Field, 1).init(a, &.{});
    defer f.deinit();
    try f.addValues(.{0}, &.{Field.one});
    try f.addValues(.{1}, &.{Field.int(5)});
    const at = Pipeline.At{ .family = f, .place = place, .point = .{ Field.int(2), Field.int(4) } };
    var x = try atg.Tensor(Q).fromSlice(a, &.{}, &.{Q.int(3)});
    defer x.deinit();
    var t = try atg.Tensor(Field).fromSlice(a, &.{}, &.{Field.int(3)});
    defer t.deinit();
    var solution = try s.run(a, x, t, &.{at}, 10);
    defer solution.deinit();
    try s.verify(a, x, t, &.{at}, solution);
    const c = solution.corrections[0];
    const points = [_][2]Field{
        .{ Field.one, Field.one },       .{ Field.int(-1), Field.one },
        .{ Field.int(2), Field.int(4) }, .{ Field.int(-2), Field.int(4) },
        .{ Field.int(3), Field.int(9) }, .{ Field.int(-3), Field.int(9) },
    };
    var expansion = try s.expansion(a, c, &points);
    defer expansion.deinit();
    const k = -(try atg.transfer.levelForBits(5, 1, 28, 3));
    try w.print(
        \\def primePower : ℕ := {d}
        \\theorem round_five : 5^(3*primePower) ≤ 2^28 ∧ 2^28 < 5^(3*(primePower+1)) := by decide +kernel
        \\def cleared (a b : ℂ) := (0:ℂ)
        \\
    , .{k});
    const exponents = [_][2]i32{ .{ 0, 0 }, .{ 0, 1 }, .{ 0, 2 }, .{ 1, 0 }, .{ 1, 1 } };
    const variables = [_][]const u8{ "A", "B", "C", "D", "E" };
    var lifts: [5]i128 = undefined;
    var coeffs: [5]i128 = undefined;
    if (c.scalars.len != 5 or c.reduced.denominator_degree != 2 or !solution.multiplier.value.eql(Field.one)) return error.InvalidCorrection;
    for (exponents, 0..) |exp, j| {
        for (c.reduced.numerator.terms.items, c.scalars) |term, value| {
            if (!std.mem.eql(i32, &term.exp, &exp)) continue;
            const coeff = term.value.data[0].coeff[0];
            const lift = value.coeff[0];
            if (coeff.den != 1 or lift.den != 1) return error.NonIntegral;
            coeffs[j] = coeff.num;
            lifts[j] = lift.num;
            try w.print("    + {d} * a^{d} * b^{d}\n", .{ coeff.num, exp[1], exp[0] });
            break;
        } else return error.InvalidReduction;
    }
    try w.writeAll(
        \\theorem coordinate_ring (a b : ℂ) (h : b^2 = a) :
        \\    (1 + a + 5*b)^2 = cleared a b := by
        \\  unfold cleared
        \\  linear_combination 25*h
        \\theorem local_lifts :
        \\
    );
    for (lifts, exponents, 0..) |lift, exp, j| {
        const at_point = (try atg.Family(Field, 2).monomial(exp, at.point)).coeff[0].num;
        try w.print("    ((25:ℤ)*({d}) - {d}) % 4 = 0{s}\n", .{ lift, at_point, if (j == 4) " := by decide +kernel" else " ∧" });
    }
    try w.writeAll(
        \\def chartPower (A B C D E x y : ℚ) :=
        \\  (A + B*x + C*x^2 + D*y + E*x*y) / (1+x)^2
        \\theorem recovered_lift (A B C D E : ℚ) :
        \\
    );
    for (expansion.plan.grid.points, expansion.weights) |point, weight| {
        const r = weight.coeff[0];
        try w.print("    ({d}/{d}:ℚ)*chartPower A B C D E ({d}) ({d}) +\n", .{ r.num, r.den, point[1].coeff[0].num, point[0].coeff[0].num });
    }
    try w.writeAll("    0 = (0:ℚ)");
    for (lifts, variables) |v, z| try w.print(" + ({d})*{s}", .{ v, z });
    try w.writeAll(" := by\n  unfold chartPower\n  ring\n");
    const d = solution.decomposition;
    const g = d.g.data[0];
    const z = d.z.data[0];
    const l = d.l.data[0];
    if (g.den != 1 or z.den != 1 or l.den != 1) return error.NonIntegral;
    try w.print(
        \\def traceG : ℤ := {d}
        \\def traceZ : ℤ := {d}
        \\theorem corrected_trace : traceG % 4 = 0 ∧ (3:ℤ)^2 = traceG + traceZ + ({d}) ∧ traceZ = (0:ℤ)
    , .{ g.num, z.num, l.num });
    for (lifts, coeffs) |v, u| try w.print(" + ({d})*({d})", .{ v, u });
    try w.writeAll(" := by decide +kernel\n");
}

fn values(w: *Writer, items: anytype) !void {
    try w.writeByte('[');
    for (items, 0..) |v, i| {
        if (i != 0) try w.writeAll(", ");
        try w.print("{d}", .{v});
    }
    try w.writeByte(']');
}

fn booleans(w: *Writer, v: []const u1) !void {
    try w.writeByte('[');
    for (v, 0..) |x, i| {
        if (i != 0) try w.writeAll(", ");
        try w.writeAll(if (x == 1) "true" else "false");
    }
    try w.writeByte(']');
}

fn feedback(a: Allocator, w: *Writer) !void {
    try w.writeAll(
        \\namespace DescentCheck
        \\noncomputable section
        \\open AtgCheck.StageDescent
        \\
    );
    const D = atg.descent;
    const power = D.clock.Power;
    const parameters = D.clock.Parameters{ .first = 4096, .cutoff = 32, .w = 2, .b0 = 1, .d = try power.init(1, 25), .kappa = try power.init(9, 100) };
    var clock = try D.clock.Schedule.init(a, parameters);
    defer clock.deinit();
    try clock.verify(a, parameters);
    const first = clock.levels[0];
    const last = clock.levels[3];
    try w.print(
        \\def fixture : Schedule := ⟨{d}, {d}, {d}, {d}, {d}, by decide, by decide, by decide⟩
        \\theorem descent_rows : (List.range 5).map fixture.g = [{d}, {d}, {d}, {d}, {d}] := by decide +kernel
        \\theorem descent_last : fixture.J = {d} := by
        \\  have yes : 3 < fixture.J := (fixture.last 3).mpr (by decide +kernel)
        \\  have no : ¬ 4 < fixture.J := mt (fixture.last 4).mp (by decide +kernel)
        \\  omega
        \\theorem exact_width : ({d}-1:ℕ)^100 < {d}^109 ∧ {d}^109 ≤ {d}^100 := by decide +kernel
        \\theorem first_delay : fixture.g {d} = {d} ∧ {d}^25 ≤ {d}^24 := by decide +kernel
        \\
    , .{ parameters.first, parameters.first, parameters.w, parameters.b0, parameters.cutoff, first.height, first.child, clock.levels[1].child, clock.levels[2].child, clock.terminal, clock.levels.len, last.width, last.height, last.height, last.width, first.due.?, first.delay, first.delay, first.height });
    const rates = D.rates.Rates{ .n = 4, .e = 8, .a = try power.init(1, 1), .kappa = try power.init(1, 16), .epsilon = try power.init(1, 1) };
    const step = try rates.step(64);
    try w.print(
        \\theorem descent_budget : ({d}-1:ℕ)^2 < 2*(8+64/16)^2 ∧ 2*(8+64/16)^2 ≤ {d}^2 ∧ ({d}:ℕ) = 2*(8+64/16) := by decide +kernel
        \\
    , .{ step.initial_budget, step.initial_budget, step.after });
    const cp = D.change.Parameters{ .rails = 3, .path_rate = 11, .precision = 5012, .shift_rate = 6, .descriptor_bits = 1 };
    const z = try cp.window(10, 17);
    try w.print(
        \\def window : Window := ⟨{d}, 10, 17, {d}, {d}, by decide, by decide, by decide, by decide⟩
        \\theorem window_lower : window.low = ({d}:ℤ) ∧ window.high = {d} ∧ window.bits = {d} := by decide +kernel
        \\theorem window_grid : window.budget {d} = {d} ∧ window.c * window.U = {d} := by decide +kernel
        \\
    , .{ cp.rails, cp.path_rate, cp.precision, z.lower, z.upper, z.path_bits, z.max_increment, z.denominator, z.routing_bits });
    var sp = try D.splice.Plan.init(a, .{ .side = 4, .axes = 1, .rails = 1, .requests = 3 }, 2);
    defer sp.deinit();
    const bounds = try sp.price(a, 10, 80, Q.int(2));
    try w.print(
        \\theorem axial_total : ({d}:ℕ) = 2*{d}*{d} - 2*{d} := by decide +kernel
        \\theorem rail_rebate : (2-({d}:ℚ)/{d})*{d} = ({d}+2*{d}-80/4)/{d} := by norm_num
        \\#print axioms descent_last
        \\#print axioms window_grid
        \\#print axioms rail_rebate
        \\end
        \\end DescentCheck
        \\
    , .{ bounds.projected.num, bounds.scale, sp.rails, sp.pairs, bounds.delta.num, bounds.delta.den, sp.rails, bounds.projected.num, sp.pairs, bounds.scale });
    try wires(a, w);
    try recorded(a, w);
    try controller(a, w);
    try w.writeAll(
        \\#print axioms tiled_consistency
        \\#print axioms observed_slices
        \\#print axioms identity_plus
        \\end
        \\end FeedbackCheck
        \\
    );
}

fn wires(a: Allocator, w: *Writer) !void {
    const C = atg.controller;
    try w.writeAll(
        \\namespace FeedbackCheck
        \\noncomputable section
        \\open AtgCheck.Feedback
        \\
    );
    const key = try C.balance.bin(19, 4);
    try w.print(
        \\theorem balance_bucket : Balance.bin (L:=4) (b:=8) (x:=19) (by decide) (by decide) = some ({d}, {d}) := by decide +kernel
        \\
    , .{ (key >> 65) - 1, key & ((1 << 65) - 1) });
    var h = try C.router.Hardware.init(a, .{ .factors = 2, .bundles = 2, .intervals = 2, .quantum = 1 }, .{});
    defer h.deinit();
    const dest = [_]usize{ 1, 0, 1, 1, 0, 1, 0, 0 };
    var p = try h.configure(a, &dest);
    defer p.deinit();
    try p.verify(a, h, &dest);
    try w.writeAll("def requested : Fin 8 → ℕ := !");
    try values(w, &dest);
    try w.writeAll("\ndef delivered : Fin 8 → Fin 8 := !");
    try values(w, p.order);
    try w.writeAll(
        \\
        \\theorem interval_destination : ∀ i, requested (delivered i) = i.val/4 := by decide +kernel
        \\theorem interval_unique : ∀ i j, delivered i = delivered j → i = j := by decide +kernel
        \\
    );
    const spec = C.packing.Parameters{ .factors = 2, .quantum = 2, .lambda = 4, .per_factor = 4 };
    var messages = try C.packing.Packing.init(a, spec, &.{ .{ .from = 1, .to = 0, .bits = 1 }, .{ .from = 0, .to = 1, .bits = 1 } });
    defer messages.deinit();
    const input = try messages.encode(a, &.{ 1, 1 });
    defer a.free(input);
    const output = try messages.pins(a, input);
    defer a.free(output);
    try w.print("def layout : Tape {d} := ⟨{d}, {d}, by decide, by decide⟩\n", .{ input.len, spec.lambda, output.len });
    try w.writeAll("def active : Word 4 := !");
    try booleans(w, input);
    try w.writeAll("\ntheorem duplicated_tape : List.ofFn (layout.encode active) = ");
    try booleans(w, output);
    try w.writeAll(" := by decide +kernel\n");
    const size = try C.scale.Depth.init(3, 1024, 512);
    try w.print(
        \\theorem rounded_depth : 512*2^({d}-1) < (256:ℕ)*{d} ∧ 256*{d} ≤ (512:ℕ)*2^{d} := by decide +kernel
        \\
    , .{ size.depth, size.numerator, size.numerator, size.depth });
}

fn recorded(a: Allocator, w: *Writer) !void {
    const C = atg.controller;
    const d = C.trace.Device{ .mode = .side, .machine = .{ .bits = 8, .capacity = 1, .steps = 1, .code = &.{.{ .op = .accept }}, .input = &.{1} }, .outputs = &.{0} };
    const b = C.trace.Limits{ .tile = 4 };
    var t = try C.trace.Trace.issue(a, d, b, &.{0});
    defer t.deinit();
    try t.local(a, d, b, &.{0});
    var addresses: [8]usize = undefined;
    var reads: [8]u128 = undefined;
    var written: [8]u128 = undefined;
    for (t.rows, &addresses, &reads, &written) |v, *x, *y, *z| {
        x.* = v.address;
        y.* = v.before;
        z.* = v.after;
    }
    try w.writeAll("def cells : Fin 8 → ℕ := !");
    try values(w, &addresses);
    try w.writeAll("\ndef before : Fin 8 → ℕ := !");
    try values(w, &reads);
    try w.writeAll("\ndef after : Fin 8 → ℕ := !");
    try values(w, &written);
    const exchanges = try t.shape.grid.messages(a);
    defer a.free(exchanges);
    try w.print(
        \\
        \\theorem tile_xor : (Tiles.peer (a:=1) (b:=2) 2 ({d}, 3)).1.val = {d} ∧ ({d}:ℕ) = 2*4 := by decide +kernel
        \\def simulate : ℕ → ℕ → ℕ
        \\  | 0 => fun _ => 0
        \\  | i+1 => fun x => if h : i < 8 then
        \\      if cells ⟨i,h⟩ = x then after ⟨i,h⟩ else simulate i x
        \\    else simulate i x
        \\theorem simulated (n x : ℕ) : Memory.history cells after n x = simulate n x := by
        \\  induction n with
        \\  | zero => rfl
        \\  | succ n ih =>
        \\    simp only [Memory.history, simulate, ih]
        \\theorem tiled_reads : ∀ i, before i = simulate i.val (cells i) := by decide +kernel
        \\theorem tiled_consistency : Memory.adjacent (Memory.last (b:=3) cells before after) := by
        \\  apply (Memory.final (b:=3) cells before after).mpr
        \\  intro i
        \\  rw [simulated]
        \\  exact tiled_reads i
        \\
    , .{ exchanges[0].from, exchanges[0].to, t.tape.records.len });
}

fn integerList(w: *Writer, items: anytype) !void {
    try w.writeByte('[');
    for (items, 0..) |x, j| {
        if (j != 0) try w.writeAll(", ");
        const z = try x.toDyadic();
        if (z.exp < 0 or z.exp > 24) return error.InvalidExponent;
        try w.print("{d}", .{z.m << @intCast(z.exp)});
    }
    try w.writeByte(']');
}

fn controller(a: Allocator, w: *Writer) !void {
    const C = atg.controller;
    const source = try C.sourceBits(a, C.image(), 5, 256);
    defer a.free(source);
    const labels = [_]C.side.Label{ .{ .word = .{ .length = 1, .value = 0 }, .exponent = 0 }, .{ .word = .{ .length = 1, .value = 1 }, .exponent = 0 } };
    const theta = [_]C.side.Label{.{ .word = .{ .length = 0, .value = 0 }, .exponent = 0 }};
    const cat = C.side.Catalog{ .selectors = &labels, .descriptors = &theta, .width = 1, .pins = &.{ .{ .literal = 0 }, .{ .source = 0 } } };
    const graph = atg.program.Program{ .bits = 3, .pins = &.{ 0, 1, 2 }, .gates = &.{ .equal(0, 1), .pin(2, 1) } };
    const m = C.model.Model{ .rails = 1, .catalog = cat, .source = source, .graph = graph, .settings = &.{.{ .key = .{ .old = 0 }, .exponent = 0, .task = graph }} };
    const layout = C.jobs.Layout{ .axes = 1, .p = 1, .intervals = 1, .channels = .{ .factors = 1, .quantum = 1, .lambda = 8, .per_factor = 16 } };
    var h = try C.jobs.Hardware.init(a, layout, .{});
    defer h.deinit();
    var result = try C.execution.self(a, h, m, .{});
    defer result.deinit();
    var capture = try C.capture.observe(a, h, m, result, .{});
    defer capture.deinit();
    try w.writeAll("def original : List ℤ := ");
    try integerList(w, capture.original);
    try w.writeAll("\ndef observed : Fin 4 → ℤ := !");
    try integerList(w, result.z);
    try w.writeAll("\ndef reduced : Fin 4 → ℤ := !");
    try integerList(w, result.comparison.reduced);
    try w.print(
        \\
        \\def gate (i : ℕ) : ℤ := if i/2 = i%2 then 1 else 0
        \\theorem observed_slices : original = (List.range 68).map (fun i => if i < 4 then gate i else if (i-4)/4 = 4*(i%4)+3 then gate (i%4) else 0) := by decide +kernel
        \\theorem identity_plus : ∀ i, observed i = gate i.val + reduced i := by decide +kernel
        \\theorem public_witnesses : ({d}:ℕ) = 1+1 ∧ ({d}:ℕ) = 2 ∧ ({d}:ℕ) = 4+2*16*4 := by decide +kernel
        \\
    , .{ result.stats.selectors, result.stats.receipts, capture.visits });
}
