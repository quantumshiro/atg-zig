//! Emit stand-alone finite proofs for the Lean kernel. Each source and
//! target gate table is enumerated independently of the Zig contraction.
const std = @import("std");
const A = std.mem.Allocator;
const W = std.Io.Writer;
const Sum = @import("wide.zig").Sum;
const cert = @import("certified.zig");
const pg = @import("program.zig");
const ctl = @import("controller.zig");
const rw = @import("rewire.zig");
const math = std.math;

fn list(w: *W, xs: anytype) !void {
    try w.writeAll("[");
    for (xs, 0..) |x, i| {
        if (i != 0) try w.writeAll(",");
        try w.print("{d}", .{x});
    }
    try w.writeAll("]");
}

fn gateTable(w: *W, p: pg.Program) !void {
    if (p.bits > 12) return error.LeanEnumerationLimit;
    try w.print("Certified.contract {d} ", .{p.bits});
    try list(w, p.pins);
    try w.writeAll(" [");
    for (p.gates, 0..) |g, i| {
        if (i != 0) try w.writeAll(",");
        try w.writeAll("⟨");
        try list(w, g.ids[0..g.arity]);
        try w.writeAll(",");
        try list(w, g.data[0 .. @as(usize, 1) << g.arity]);
        try w.writeAll("⟩");
    }
    try w.writeAll("]");
}
pub fn wideSum(w: *W, x: Sum) !void {
    try w.writeAll("((0:ℚ)");
    for (x.digits.items) |d| {
        if (@abs(d.exp) > 4096) return error.LeanPrecisionLimit;
        try w.print(" + ({d}:ℚ)*2^({d}:ℤ)", .{ d.sign, d.exp });
    }
    try w.writeAll(")");
}
fn sum(w: *W, terms: []const cert.Term, kept: ?[]const bool, i: usize) !void {
    try w.writeAll("(0");
    for (terms, 0..) |t, j| {
        if (kept) |flags| if (!flags[j]) continue;
        if (@abs(t.exponent) > 4096) return error.LeanPrecisionLimit;
        try w.print(" + ({s}{d} {d} : ℚ)*2^({d}:ℤ)", .{ if (kept == null) "src" else "dst", j, i, t.exponent });
    }
    try w.writeAll(")");
}
fn rows(a: A, w: *W, name: []const u8, terms: []const cert.Term) !void {
    for (terms, 0..) |t, j| {
        try w.print("def {s}{d} := ", .{ name, j });
        try gateTable(w, t.program);
        try w.writeAll("\n");
        var ref = try t.program.contract(a, false);
        defer ref.deinit();
        for (ref.data, 0..) |v, i| try w.print("@[simp] theorem {s}{d}e{d} : {s}{d} {d} = ({d}:ℤ) := by decide +kernel\n", .{ name, j, i, name, j, i, v });
    }
}
/// Emits one namespace per file. An error means discard the partial file.
pub fn report(a: A, w: *W, terms: []const cert.Term, opts: []const rw.Options, b: cert.Budget, r: ctl.Report) !void {
    try r.verify(a, terms, opts, b);
    if (b.precision > 4096 or b.denominator > 4096) return error.LeanPrecisionLimit;
    try w.writeAll("namespace CheckedController\nopen AtgCheck\nset_option exponentiation.threshold 8192\n");
    try rows(a, w, "src", terms);
    try rows(a, w, "dst", r.reduced);
    const witness = r.witness;
    try w.writeAll("def image : List ℕ := ");
    try list(w, &ctl.image());
    try w.writeAll("\nexample : image = Certified.codeImage := by decide +kernel\n");
    const advice = try a.alloc(usize, r.selectors);
    defer a.free(advice);
    advice[0] = 0;
    var index: usize = 1;
    for (witness.kept, 0..) |kept, i| if (kept) {
        advice[index] = i + 1;
        index += 1;
    };
    try w.writeAll("def advice : List ℕ := ");
    try list(w, advice);
    try w.writeAll("\n");
    for (0..r.selectors) |i| {
        const out = try ctl.dispatch(a, ctl.image(), i, advice);
        try w.print("example : Certified.select image advice {d} = some {d} := by decide +kernel\n", .{ i, out });
    }
    try w.print("example : Certified.select image advice {d} = none := by decide +kernel\n", .{r.selectors});
    for (r.plans, 0..) |p, j| {
        for (p.contraction.steps, 0..) |s, h| {
            try w.print("def stage{d}n{d} := ", .{ j, h });
            try gateTable(w, s.program);
            try w.writeAll("\n");
            for (0..r.z.len) |i| try w.print("example : src{d} {d} = 2^{d} * stage{d}n{d} {d} := by decide +kernel\n", .{ j, i, s.exponent, j, h, i });
        }
    }
    const count = witness.correction.len;
    const bits = if (count == 0) 0 else math.log2_int_ceil(usize, count);
    try w.print("example : ({d}:ℕ) ≤ 2^{d} ∧ 2*(2*{d}-1)*{d} = {d} ∧ {d} ≤ {d} ∧ {d} < 2*{d} := by decide\n", .{ count, bits, b.k, bits, witness.upper, witness.upper, b.max_value, b.max_value, b.rails });
    // C is a sum of products of single-bit indicator functions.
    try w.writeAll("noncomputable def correction (_x : ℕ) : ℚ := 0");
    for (witness.correction) |rect| {
        try w.writeAll(" + ");
        try wideSum(w, rect.coefficient);
        for (0..2 * b.rails) |bit| {
            const m = @as(usize, 1) << @intCast(bit);
            if (rect.mask & m != 0) try w.print(" * (if _x.testBit {d} = {s} then 1 else 0)", .{ bit, if (rect.value & m != 0) "true" else "false" });
        }
    }
    try w.writeAll("\n");
    for (witness.correction) |rect| {
        try w.writeAll("example : ∃ d : ℤ, ");
        try wideSum(w, rect.coefficient);
        try w.print(" * (2:ℚ)^{d} = d := by\n  refine ⟨0", .{b.denominator});
        for (rect.coefficient.digits.items) |d| try w.print(" + ({d})*2^{d}", .{ d.sign, d.exp + b.denominator });
        try w.writeAll(", by norm_num⟩\n");
    }
    if (b.rails == 1 and count == 1) {
        const rect = witness.correction[0];
        try w.writeAll("noncomputable def C : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => correction (2*i.val+j.val)\n");
        try w.writeAll("theorem C_rank : C.rank ≤ 1 := by\n  apply Certified.correction_rank 1 C (Matrix.of fun _i _ => ");
        try wideSum(w, rect.coefficient);
        if (rect.mask & 2 != 0) try w.print(" * (if _i.val = {d} then 1 else 0)", .{rect.value >> 1});
        try w.writeAll(") (Matrix.of fun _ _j => ");
        if (rect.mask & 1 != 0) try w.print("if _j.val = {d} then 1 else 0", .{rect.value & 1}) else try w.writeAll("1");
        try w.writeAll(")\n  ext i j\n  fin_cases i <;> fin_cases j <;> norm_num [C, Matrix.mul_apply, correction, Nat.testBit]\n");
    }
    for (witness.errors, 0..) |v, i| {
        try w.print("theorem near{d} : OAI.NumberTheory.HeckeWeil.Flats.Near {d} (", .{ i, b.precision });
        try sum(w, terms, null, i);
        try w.print(" - correction {d}) ", .{i});
        try sum(w, r.reduced, witness.kept, i);
        try w.writeAll(" := by\n  apply Certified.split _ _ _ _ ");
        try wideSum(w, v.high);
        try w.writeAll(" ");
        try wideSum(w, v.low);
        try w.writeAll(" (0");
        for (v.high.digits.items) |d| try w.print(" + ({d})*2^{d}", .{ d.sign, d.exp - b.precision });
        try w.writeAll(")\n  · norm_num [correction, Nat.testBit]\n  · norm_num\n  · norm_num\n");
        try w.writeAll("example : ");
        try wideSum(w, r.f[i]);
        try w.writeAll(" = ");
        try sum(w, r.reduced, witness.kept, i);
        try w.writeAll(" := by norm_num\nexample : ");
        try wideSum(w, r.z[i]);
        try w.writeAll(" - ");
        try wideSum(w, r.f[i]);
        try w.print(" = {d} := by norm_num\n", .{@intFromBool(ctl.diagonal(i, b.rails))});
    }
    try w.writeAll("end CheckedController\n#print axioms AtgCheck.Certified.split\n#print axioms AtgCheck.Certified.rectangle_pure\n#print axioms AtgCheck.Certified.correction_price\n#print axioms AtgCheck.Certified.star_bound\n#print axioms AtgCheck.Certified.correction_rank\n");
}
