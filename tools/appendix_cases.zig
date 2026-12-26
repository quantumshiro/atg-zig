//! Small, closed obligations emitted from the actual finite code and exterior routines.
const std = @import("std");
const atg = @import("atg");
const Writer = std.Io.Writer;
const Allocator = std.mem.Allocator;

pub fn emit(a: Allocator, w: *Writer) !void {
    try abelian(a, w);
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
