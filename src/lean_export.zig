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
/// Kernel-checkable sign and exponent pairs at the full i64 range.
pub fn sparseSum(w: *W, x: Sum) !void {
    try x.validate();
    try w.writeAll("[");
    for (x.digits.items, 0..) |d, i| {
        if (i != 0) try w.writeAll(",");
        try w.print("({d},{s})", .{ d.exp, if (d.sign < 0) "true" else "false" });
    }
    try w.writeAll("]");
}

/// A rational expression for direct numerical proofs. Prefer sparseSum
/// and Binary.eq_ok for certificates with very large exponents.
pub fn wideSum(w: *W, x: Sum) !void {
    try x.validate();
    for (x.digits.items) |d| if (@abs(d.exp) > 4096) {
        try w.writeAll("(AtgCheck.Binary.value ");
        try sparseSum(w, x);
        return w.writeAll(")");
    };
    try w.writeAll("((0:ℚ)");
    for (x.digits.items) |d| try w.print(" + ({d}:ℚ)*2^({d}:ℤ)", .{ d.sign, d.exp });
    try w.writeAll(")");
}
fn sum(w: *W, terms: []const cert.Term, kept: ?[]const bool, i: usize) !void {
    try w.writeAll("[");
    var comma = false;
    for (terms, 0..) |t, j| {
        if (kept) |flags| if (!flags[j]) continue;
        if (comma) try w.writeAll(",");
        try w.print("({s}{d} {d},{d})", .{ if (kept == null) "src" else "dst", j, i, t.exponent });
        comma = true;
    }
    try w.writeAll("]");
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
    try w.writeAll("namespace CheckedController\nopen AtgCheck\nopen OAI.NumberTheory.HeckeWeil.Flats (Ent Near)\n");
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
    for (witness.correction, 0..) |rect, k| {
        if (rect.slice != 0) return error.InvalidShape;
        try w.print("def coefficient{d} : Binary.Number := ", .{k});
        try sparseSum(w, rect.coefficient);
        try w.print("\nexample : Ent (-{d}) (Binary.value coefficient{d}) := Binary.grid_ok (by decide +kernel)\n", .{ b.denominator, k });
    }
    try w.writeAll("def rects (_x : ℕ) : Binary.Number := []");
    for (witness.correction, 0..) |rect, k| {
        try w.print(" ++ Binary.mask _x {d} {d} coefficient{d}", .{ rect.mask, rect.value, k });
    }
    try w.writeAll("\ndef correction (x : ℕ) : ℚ := Binary.value (rects x)\n");
    if (b.rails == 1 and count == 1) {
        const rect = witness.correction[0];
        try w.writeAll("noncomputable def C : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => correction (2*i.val+j.val)\n");
        try w.writeAll("theorem C_rank : C.rank ≤ 1 := by\n  apply Certified.correction_rank 1 C (Matrix.of fun _i _ => Binary.value coefficient0");
        if (rect.mask & 2 != 0) try w.print(" * (if _i.val = {d} then 1 else 0)", .{rect.value >> 1});
        try w.writeAll(") (Matrix.of fun _ _j => ");
        if (rect.mask & 1 != 0) try w.print("if _j.val = {d} then 1 else 0", .{rect.value & 1}) else try w.writeAll("1");
        try w.writeAll(")\n  ext i j\n  fin_cases i <;> fin_cases j <;> norm_num [C, Matrix.mul_apply, correction, rects, Binary.mask_ok, show Binary.value [] = 0 from rfl]\n");
    }
    for (witness.errors, 0..) |v, i| {
        try w.print("def original{d} : List (ℤ × ℤ) := ", .{i});
        try sum(w, terms, null, i);
        try w.print("\ndef reduced{d} : List (ℤ × ℤ) := ", .{i});
        try sum(w, r.reduced, witness.kept, i);
        try w.print("\ndef high{d} : Binary.Number := ", .{i});
        try sparseSum(w, v.high);
        try w.print("\ndef low{d} : Binary.Number := ", .{i});
        try sparseSum(w, v.low);
        try w.print("\ntheorem checked{d} : Binary.split {d} {d} (Binary.terms original{d}) (Binary.terms reduced{d}) (rects {d}) high{d} low{d} = true := by decide +kernel\n", .{ i, b.precision, b.denominator, i, i, i, i, i });
        try w.print("theorem near{d} : Near {d} (Binary.evaluate original{d} - correction {d}) (Binary.evaluate reduced{d}) := Binary.near_terms checked{d}\n", .{ i, b.precision, i, i, i, i });
        try w.print("theorem retained{d} : Binary.value ", .{i});
        try sparseSum(w, r.f[i]);
        try w.print(" = Binary.evaluate reduced{d} := by rw [← Binary.terms_ok]; exact Binary.eq_ok (by decide +kernel)\n", .{i});
        try w.print("theorem identity{d} : Binary.value ", .{i});
        try sparseSum(w, r.z[i]);
        try w.print(" - Binary.evaluate reduced{d} = {d} := by\n  rw [← retained{d}]\n  have h := Binary.eq_ok (xs := ", .{ i, @intFromBool(ctl.diagonal(i, b.rails)), i });
        try sparseSum(w, r.z[i]);
        try w.writeAll(") (ys := ");
        try sparseSum(w, r.f[i]);
        try w.print(" ++ Binary.integer {d}) (by decide +kernel)\n  rw [h,Binary.append,Binary.integer_ok]\n  simp\n", .{@intFromBool(ctl.diagonal(i, b.rails))});
    }
    try w.writeAll("end CheckedController\n#print axioms AtgCheck.Binary.split_ok\n#print axioms AtgCheck.Binary.near_terms\n#print axioms AtgCheck.Certified.split\n#print axioms AtgCheck.Certified.rectangle_pure\n#print axioms AtgCheck.Certified.correction_price\n#print axioms AtgCheck.Certified.star_bound\n#print axioms AtgCheck.Certified.correction_rank\n");
}

const wide = @import("wide.zig");
const rails = @import("rails.zig");

fn declare(w: *W, name: []const u8, i: usize, x: Sum) !void {
    try w.print("def {s}{d} : Binary.Number := ", .{ name, i });
    try sparseSum(w, x);
    try w.writeAll("\n");
}

fn tail(w: *W, a: A, i: usize, p: i64, source: Sum, target: Sum, correction: ?Sum) !void {
    var h = try source.clone(a);
    defer h.deinit(a);
    try h.append(a, target, true);
    if (correction) |v| try h.append(a, v, true);
    var l = try h.residue(a, p);
    defer l.deinit(a);
    try h.append(a, l, true);
    try declare(w, if (correction != null) "gFirst" else "gSecond", i, h);
    try declare(w, if (correction != null) "lFirst" else "lSecond", i, l);
}

/// Check both splits of Section 15 and the final recovery. All input
/// values are independently named, including the proposed corrections.
pub fn recovery(a: A, w: *W, e: usize, z: wide.Tensor, zhat: wide.Tensor, f: wide.Tensor, result: rails.WideRecovery) !void {
    if (e == 0 or e >= @bitSizeOf(usize) / 2) return error.InvalidDimension;
    var id = try rails.identityWide(a, e);
    defer id.deinit();
    for ([_]wide.Tensor{ z, zhat, f, result.correction, result.high, result.low }) |t| {
        try t.validate();
        if (!std.mem.eql(usize, t.dims, id.dims)) return error.InvalidShape;
    }
    const b = result.denominator_bits;
    try w.writeAll("namespace WideFrame\nopen AtgCheck\nopen OAI.NumberTheory.HeckeWeil.Flats (Ent Near)\n");
    for (id.data, 0..) |want, i| {
        try declare(w, "ideal", i, want);
        try declare(w, "orig", i, z.data[i]);
        try declare(w, "fast", i, zhat.data[i]);
        try declare(w, "stage", i, f.data[i]);
        try declare(w, "corr", i, result.correction.data[i]);
        try declare(w, "large", i, result.high.data[i]);
        try declare(w, "tiny", i, result.low.data[i]);
        try tail(w, a, i, @intCast(100 * e), z.data[i], zhat.data[i], result.correction.data[i]);
        try tail(w, a, i, @intCast(20 * e), f.data[i], zhat.data[i], null);
        try w.print("theorem first{d} : Binary.split {d} {d} orig{d} fast{d} corr{d} gFirst{d} lFirst{d} = true := by decide +kernel\n", .{ i, 100 * e, b, i, i, i, i, i });
        try w.print("theorem second{d} : Binary.split {d} 0 stage{d} fast{d} [] gSecond{d} lSecond{d} = true ∧ Binary.grid {d} gSecond{d} = true := by decide +kernel\n", .{ i, 19 * e, i, i, i, i, 20 * e, i });
        try w.print("theorem reconstructed{d} : Binary.recovery {d} {d} ideal{d} orig{d} stage{d} corr{d} large{d} tiny{d} = true := by decide +kernel\n", .{ i, e, b, i, i, i, i, i, i });
        try w.print("theorem exact{d} : Binary.value ideal{d} = Binary.value corr{d} + Binary.value large{d} + Binary.value tiny{d} := (Binary.recovery_ok reconstructed{d}).2.1\n", .{ i, i, i, i, i, i });
    }
    try w.writeAll("#print axioms AtgCheck.Binary.recovery_ok\n#print axioms AtgCheck.Rail.barrier\n#print axioms AtgCheck.Rail.obstruction\nend WideFrame\n");
}
