//! Compare the actual labels with the action used in the Poincaré proof.
const std = @import("std");
const graph = @import("atg").poincare;
const Writer = std.Io.Writer;

fn cells(w: *Writer, v: [8]u1) !void {
    try w.writeAll("![");
    for (0..4) |i| {
        if (i != 0) try w.writeByte(',');
        try w.print("![{d},{d}]", .{ v[2 * i], v[2 * i + 1] });
    }
    try w.writeByte(']');
}

pub fn emit(w: *Writer) !void {
    try w.writeAll(
        \\
        \\namespace Voucher
        \\open AtgCheck.Poincare
        \\abbrev Cell := Fin 2 → ZMod 2
        \\theorem binary : ∀ a : Cell, a+a=0 := by
        \\  intro a
        \\  ext i
        \\  change a i + a i = 0
        \\  rw [← two_mul,show (2:ZMod 2)=0 from by decide,zero_mul]
        \\noncomputable def H := power (uniform binary) (2:Fin 4) 6 binary
        \\
    );
    const h = try graph.Power.init(2, 3, 1, 2);
    const x = [_]u1{ 0, 0, 1, 0, 1, 1, 1, 0 };
    try w.writeAll("def start : Fin 4 → Cell := ");
    try cells(w, x);
    try w.writeByte('\n');
    const Row = struct { name: []const u8, key: [7]u1, hint: []const u8 };
    const rows = [_]Row{
        .{ .name = "shear", .key = .{ 1, 0, 0, 1, 1, 1, 0 }, .hint = "shear" },
        .{ .name = "swap", .key = .{ 1, 0, 1, 1, 1, 0, 0 }, .hint = "exch,Equiv.swap_apply_def" },
        .{ .name = "lift", .key = .{ 1, 0, 0, 0, 1, 1, 1 }, .hint = "lift,Function.update" },
    };
    for (rows) |row| {
        var y = x;
        try h.apply(&y, &row.key);
        const a = row.key;
        const i = @as(u8, a[0]) + 2 * @as(u8, a[1]);
        const k = @as(u8, a[2]) + 2 * @as(u8, a[3]) + 4 * @as(u8, a[4]);
        try w.print("theorem actual_{s} : H.edge ({d},", .{ row.name, i });
        if (k < 6) try w.print(".inl {d}", .{k}) else try w.print(".inr {}", .{k == 7});
        try w.print(",![{d},{d}]) start = ", .{ a[5], a[6] });
        try cells(w, y);
        try w.print(" := by\n  funext i j\n  fin_cases i <;> fin_cases j <;> simp [H,power,{s},uniform] <;> decide +kernel\n", .{row.hint});
    }
    const p = try graph.Parameters.init(3, 4);
    const s = try p.sizes(7);
    try w.print(
        \\def packed : Encoding {d} {d} where
        \\  height := {d}
        \\  repetition := {d}
        \\  levelLog := {d}
        \\  leafRate := {d}
        \\  degreeRate := {d}
        \\  padRate := {d}
        \\  height_ok := by decide +kernel
        \\  repetition_ok := by decide +kernel
        \\  levelLog_ok := by decide +kernel
        \\  leaf_ok := by decide +kernel
        \\  degree_ok := by decide +kernel
        \\  pad_ok := by decide +kernel
        \\
        \\theorem fits : 1 + packed.degree*2^packed.logPath + packed.padding = packed.width :=
        \\  packed.room (by decide)
        \\theorem expansion (hyp : AtgCheck.Mesh.Gap 3 4) :
        \\    Family packed.width packed.degree ((2:ℝ)^packed.gamma) :=
        \\  packed.verified (by decide) hyp
        \\end Voucher
        \\
    , .{ p.axes, p.gap_bits, p.depth, p.copies_log, p.levels_log, s.leaf.coefficient, s.degree.coefficient, s.padding.factor.coefficient });
}
