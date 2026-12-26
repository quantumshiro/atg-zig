//! Small, closed obligations emitted from the actual finite code and exterior routines.
const std = @import("std");
const atg = @import("atg");
const Writer = std.Io.Writer;
const Allocator = std.mem.Allocator;

pub fn emit(a: Allocator, w: *Writer) !void {
    try abelian(a, w);
    try scored(a, w);
}

fn vector(w: *Writer, values: []const usize) !void {
    try w.writeAll("![");
    for (values, 0..) |v, i| try w.print("{s}{d}", .{ if (i == 0) "" else ",", v });
    try w.writeAll("]");
}

fn matrix(w: *Writer, rows: []const usize, width: usize) !void {
    try w.writeAll("![");
    for (0..rows.len / width) |i| {
        if (i != 0) try w.writeAll(",");
        try vector(w, rows[i * width ..][0..width]);
    }
    try w.writeAll("]");
}

fn abelian(a: Allocator, w: *Writer) !void {
    var c = try atg.code.Code.generate(a, &.{ .cyclic(4), .cyclic(4) }, &.{ 2, 1 }, &.{ 1, 1 }, 4);
    defer c.deinit();
    const order = [_]usize{ 0, 1 };
    var digits = try c.digits(a, &order);
    defer digits.deinit();
    try digits.verify(a, c, &order);
    try w.writeAll(
        \\
        \\namespace AbelianCheck
        \\open AtgCheck.Abelian
        \\abbrev Clock := ZMod 4
        \\def component (i : Fin 2) : Clock →+ Clock :=
        \\  if i = 0 then AddMonoidHom.id _ + AddMonoidHom.id _ else AddMonoidHom.id _
        \\def offset : Fin 2 → Clock := ![1,1]
        \\
    );
    try w.writeAll("def codeRows : Fin 4 → Fin 2 → ℕ := ");
    try matrix(w, c.entries, 2);
    try w.writeAll("\ndef localDigits : Fin 4 → Fin 2 → ℕ := ");
    try matrix(w, digits.encoded, 2);
    try w.writeAll("\ndef placeValues : Fin 2 → ℕ := ");
    try vector(w, digits.radices);
    try w.writeAll("\ndef decodeRow : Fin 4 → Fin 4 := ");
    try vector(w, digits.decoder);
    try w.writeAll(
        \\
        \\def prefixSet (i : Fin 2) : Finset (Fin 2) := if i = 0 then ∅ else {0}
        \\def asClock (j : Fin 4) : Clock := j
        \\theorem subgroup : Separates component := by
        \\  intro a b h
        \\  exact congrFun h 1
        \\theorem words : ∀ j i, codeRows j i = (offset i + component i (asClock j)).val := by decide +kernel
        \\theorem radixTable : ∀ i, (increments component (prefixSet i) i).card = placeValues i := by decide +kernel
        \\theorem digitTable : ∀ j i, packed component (prefixSet i) i ZMod.val (offset i + component i (asClock j)) = localDigits j i := by decide +kernel
        \\theorem indexTable (j i) : localDigits j i =
        \\    (indexDigit component Fin.val (fun _ => ZMod.val) offset (asClock j) i).val := by
        \\  have e : ∀ k, prefixSet k = before Fin.val k := by decide +kernel
        \\  rw [← digitTable,e,packed_number]
        \\  rfl
        \\theorem decodeTable : ∀ j, decodeRow ⟨2*localDigits j 0 + localDigits j 1, by revert j; decide +kernel⟩ = j := by decide +kernel
        \\def rowCut : Finset (Fin 2) := {0}
        \\
    );
    var blocks = try c.cutBlocks(a, &.{0});
    defer blocks.deinit();
    try blocks.verify(a, c, &.{0});
    try w.writeAll("def blockState : Fin 4 → ℕ := ");
    try vector(w, blocks.state);
    try w.writeAll("\ndef blockWitness : Fin 2 → Fin 4 := ");
    try vector(w, blocks.representatives);
    try w.writeAll(
        \\
        \\theorem blockMinor : ∀ i, blockState (blockWitness i) = i.val := by decide +kernel
        \\theorem glueTable : ∀ i j, blockState i = blockState j ↔
        \\    ∃ k, codeRows k 0 = codeRows i 0 ∧ codeRows k 1 = codeRows j 1 := by decide +kernel
        \\
    );
    try w.print("theorem projected : projCount component rowCut = {d} := by decide +kernel\n", .{try c.projectionSize(a, &.{0})});
    try w.print("theorem rankEveryField (K : Type) [Field K] : (flattening component offset K rowCut).rank = {d} := by\n", .{try c.cutRank(a, &.{0})});
    try w.writeAll(
        \\  refine (packed_rank component K subgroup offset rowCut).trans ?_
        \\  decide +kernel
        \\#print axioms AbelianCheck.rankEveryField
        \\#print axioms AbelianCheck.indexTable
        \\#print axioms AtgCheck.Abelian.index_digits
        \\#print axioms AtgCheck.Abelian.segment_extrusion
        \\#print axioms AtgCheck.Abelian.zonotope_extrusion
        \\#print axioms AtgCheck.Abelian.projection_order_formula
        \\#print axioms AtgCheck.Abelian.gaussian_cut_formula
        \\#print axioms AtgCheck.Abelian.geometric_limit
        \\#print axioms AtgCheck.Abelian.symmetric_support
        \\#print axioms AtgCheck.Abelian.body_width
        \\end AbelianCheck
        \\
    );
}

fn whole(v: f128) !i64 {
    if (!std.math.isFinite(v) or @abs(v) > 1024 or v != @round(v)) return error.ExpectedInteger;
    return @intFromFloat(v);
}

fn scored(a: Allocator, w: *Writer) !void {
    const ex = atg.exterior;
    const left = [_]usize{ 1, 3, 0, 2 };
    const right = [_]usize{ 1, 2, 3, 4 };
    try w.writeAll(
        \\namespace ScoredCheck
        \\open AtgCheck.Scored Schanuel.ExteriorCost
        \\
    );
    try w.writeAll("def leftBlock : Fin 4 → ℕ := ");
    try vector(w, &left);
    try w.writeAll("\ndef rightBlock : Fin 4 → ℕ := ");
    try vector(w, &right);
    try w.print("\ntheorem crossingPhase : (if crossings leftBlock rightBlock = 0 then (1:ℤ) else -1) = {d} := by decide +kernel\n", .{try ex.splitSign(&left, &right)});
    var pair = try atg.Matrix(i64).fromSlice(a, 1, 2, &.{ 1, 1 });
    defer pair.deinit();
    var sector = try ex.blocks.reassemble(i64, a, pair, 1, 2, &.{ 2, 1 });
    defer sector.deinit();
    try w.writeAll(
        \\def singletonBit : Fin 3 → Col 3 := ![![1,0,0],![0,1,0],![0,0,1]]
        \\def chosen (i : Fin 3) : Slice (1 : Level 3) := ⟨singletonBit i,by revert i; decide +kernel⟩
        \\
    );
    try w.writeAll("def compiledSector : Fin 3 → Fin 3 → ℤ := ![");
    // Complementing the row subset reverses its lexicographic index.
    for (0..3) |i| {
        if (i != 0) try w.writeAll(",");
        try w.writeAll("![");
        for (0..3) |j| try w.print("{s}{d}", .{ if (j == 0) "" else ",", try sector.get(&.{ 2 - i, j }) });
        try w.writeAll("]");
    }
    try w.writeAll("]\n");
    try w.writeAll(
        \\theorem signedTable : ∀ i j, compiledSector i j = if i=j then
        \\    (if braid (two (1-singletonBit j) (singletonBit j)) = 0 then 1 else -1) else 0 := by decide +kernel
        \\theorem signedInField (K : Type) [Field K] (i j : Fin 3) :
        \\    sector (determinant (ones K Bool)) (pair_key (1 : Level 3))
        \\      (two (1-(chosen i).val) (chosen j).val) = (compiledSector i j : K) := by
        \\  rw [pair_entry,signedTable]
        \\  have h : ∀ i j, singletonBit i = singletonBit j ↔ i = j := by decide +kernel
        \\  have g : ∀ i, braid (two (1-singletonBit i) (singletonBit i)) = if i=1 then 1 else 0 :=
        \\    by decide +kernel
        \\  simp [Tensor.wire, h, orient, phase, chosen, g]
        \\  fin_cases i <;> fin_cases j <;> norm_num
        \\
    );
    try w.print("theorem sectorRank : Fintype.card (Slice (1 : Level 3)) = {d} := by rw [slice_card]; decide +kernel\n", .{try sector.cutRank(a, &.{0})});

    var shear = try atg.Matrix(i64).fromSlice(a, 2, 4, &.{ 1, 0, 1, 1, 0, 1, 0, 1 });
    defer shear.deinit();
    const weights = [_]f64{ 8, -1, 10, -3 };
    var proof = try ex.greedy.Certificate.build(i64, a, shear, &weights);
    defer proof.deinit();
    try proof.verify(i64, a, shear, &weights);
    const names = [_][]const u8{ "v₁", "v₂", "v₃", "v₄" };
    try w.writeAll(
        \\noncomputable section
        \\def shearWeights : Four → ℝ := both (two 8 (-1)) (two 10 (-3))
        \\
    );
    try w.print("def bestChoice : Bool → Four := two {s} {s}\n", .{ names[proof.selected[0]], names[proof.selected[1]] });
    try w.writeAll("theorem optimumValue (K : Type) [Field K] :\n");
    try w.print("    optimum (augment (shearMatrix K)) (augment_span _) shearWeights = {d} := by\n", .{try whole(try ex.switching.byLevels(proof))});
    try w.writeAll(
        \\  rw [shear_optimum]
        \\  norm_num [shearMax,topTwo,shearWeights,v₁,v₂,v₃,v₄,both,collect]
        \\theorem thresholdProof (K : Type) [Field K] :
        \\    Greedy (augment (shearMatrix K)) shearWeights bestChoice := by
        \\  rw [greedy_iff (augment_span _)]
        \\  refine ⟨(shear_basis K _).mpr (by decide +kernel), fun f hf => ?_⟩
        \\  refine (total_le (augment_span _) shearWeights hf).trans ?_
        \\  rw [optimumValue]
        \\  norm_num [total,Fintype.sum_bool,bestChoice,v₃,v₂,shearWeights,both,collect]
        \\
        \\open AtgCheck.Scored.Envelope
        \\def places : Fin 4 → Pos ℝ := ![(-2,0),(0,2),(1,0),(2,0)]
        \\
    );

    var one = try atg.Matrix(i64).fromSlice(a, 1, 4, &.{ 1, 1, 1, 1 });
    defer one.deinit();
    var bases = try ex.Bases.init(i64, a, one);
    defer bases.deinit();
    const x = [_]f64{ -2, 0, 1, 2 };
    const t = [_]f64{ 0, 2, 0, 0 };
    var hull = try ex.line.Envelope.init(a, bases, &x, &t);
    defer hull.deinit();
    try hull.verify(bases, &x, &t);
    if (hull.lines.len != 3) return error.UnexpectedEnvelope;
    const stages = [_][]const u8{ "first", "middle", "last" };
    for (hull.lines, stages) |l, name| try w.print("def {s} : Line := ⟨{d},{d}⟩\n", .{ name, try whole(l.m), try whole(l.t) });
    try w.writeAll(
        \\theorem polygonValid : valid first [middle,last] := by
        \\  norm_num [valid,Envelope.cross,first,middle,last]
        \\  intro c v h
        \\  cases h
        \\theorem polygon (K : Type) [Field K] :
        \\    Certified (ones K (Fin 4)) places first [middle,last] := by
        \\  have li (i : Fin 4) : LinearIndependent K (ones K (Fin 4) ∘ (fun _ : Unit => i)) := by
        \\    rw [← minor_ne,Matrix.det_unique]
        \\    exact one_ne_zero
        \\  refine ⟨polygonValid,?_,?_⟩
        \\  · intro x hx
        \\    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        \\    rcases hx with rfl | rfl | rfl
        \\
    );
    for (hull.lines, stages) |l, name| try w.print("    · exact ⟨_,li {d}, by simp [candidate,places,{s}]⟩\n", .{ bases.basis(l.basis)[0], name });
    try w.writeAll(
        \\  intro e _
        \\  have he : e = fun _ => e () := by ext; rfl
        \\  rw [he]
        \\  generalize e () = i
        \\  fin_cases i
        \\  · exact ⟨first,by simp,first,by simp,by norm_num [Below,candidate,places,first]⟩
        \\  · exact ⟨middle,by simp,middle,by simp,by norm_num [Below,candidate,places,middle]⟩
        \\  · exact ⟨middle,by simp,last,by simp,by norm_num [Below,candidate,places,middle,last]⟩
        \\  · exact ⟨last,by simp,last,by simp,by norm_num [Below,candidate,places,last]⟩
        \\theorem polygonLimit {K : Type} [Field K] (r : TensorRate.Rates K ℝ) (hr : r.d = dist) :
        \\    ScoredLimit places (M (ones K (Fin 4)) r places) (value first [middle,last]) :=
        \\  scored_line r hr (polygon K)
        \\end
        \\
        \\#print axioms ScoredCheck.crossingPhase
        \\#print axioms ScoredCheck.signedInField
        \\#print axioms ScoredCheck.sectorRank
        \\#print axioms ScoredCheck.thresholdProof
        \\#print axioms ScoredCheck.polygonLimit
        \\#print axioms AtgCheck.Scored.block_window
        \\#print axioms AtgCheck.Scored.transport_bound
        \\#print axioms AtgCheck.Scored.Envelope.scored_line
        \\#print axioms AtgCheck.Scored.Mixture.body_confidence
        \\end ScoredCheck
        \\
    );
}
