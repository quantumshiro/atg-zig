//! Replay complete switch rows, compare the symbolic heights with
//! the Lean subdivision, and decode the actual worker image on itself.
const std = @import("std");
const atg = @import("atg");
const switches = atg.potential.probes.switches;
const factor = atg.controller.factor;
const Program = atg.controller.decoder.Program;

pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    try w.writeAll(
        \\
        \\namespace FinitePipeline
        \\open AtgCheck.Probe
        \\def pass (x row : List ℕ) := row.map fun i => x[i]?.getD 8
        \\def rows : List (List ℕ) := [
    );
    const tags = [_]usize{ 3, 0, 2, 1 };
    var net = try switches.Network.compile(a, &tags, 1, .small, .{});
    defer net.deinit();
    for (net.plan.stages, 0..) |_, j| {
        var row: [4]usize = undefined;
        try net.tagsFor(j, 0, &row);
        if (j != 0) try w.writeByte(',');
        try w.print("[{d},{d},{d},{d}]", .{ row[0], row[1], row[2], row[3] });
    }
    try w.writeAll(
        \\]
        \\theorem pilot_rows : rows.length = 19 ∧ rows.foldl pass [0,1,2,3] = [3,0,2,1] := by decide +kernel
        \\theorem pilot_full : rows.all (fun x => x.length == 4 && [0,1,2,3].all (fun i => x.contains i)) = true := by decide +kernel
        \\
    );
    var g = try switches.Network.compile(a, &tags, 1, .paper, .{});
    defer g.deinit();
    try w.writeAll("def fullRoute : List ℕ := [");
    for (0..4) |i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{d}", .{try g.destination(i)});
    }
    try w.writeAll("]\ntheorem pilot_dest : fullRoute = [1,3,2,0] := by decide +kernel\n");
    const sizes = try switches.Heights.init(512, 2);
    try w.print("theorem pilot_size : Subdivision.profile 2 512 0 = ⟨386,{d},514⟩ ∧ Subdivision.profile 2 512 27 = ⟨378,{d},566⟩ := by decide +kernel\n", .{ sizes.outer, sizes.middle });
    const toggle = try factor.Check.init(&.{.{ .shared = 128 }}, &.{ 1, -1 });
    const parity = try factor.Check.init(&.{ .{ .private = 1 }, .{ .rail = 0 } }, &.{ -1, 1, 1, -1 });
    var p = try Program.compile(a, &.{ toggle, parity, toggle }, .{});
    defer p.deinit();
    try w.writeAll("def firmware : List Bool := [");
    for (p.code, 0..) |b, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{}", .{b == 1});
    }
    try w.writeAll(
        \\]
        \\def byte (x : List Bool) (i : ℕ) := x[i]?.getD false
        \\def localSign (q : List Bool) (r : Bool) :=
        \\  let j := 2*(2*(byte q 1).toNat + r.toNat)
        \\  AtgCheck.Feedback.Bridge.sign (byte firmware j) (byte firmware (j+1))
        \\theorem pilot_table : firmware.length = 8 ∧ ([0,1,2,3].map fun j => AtgCheck.Feedback.Bridge.sign (byte firmware (2*j)) (byte firmware (2*j+1))) = [-1,1,1,-1] := by decide +kernel
        \\
    );
    try w.print("theorem pilot_self : localSign firmware false = ({d}) ∧ localSign firmware true = ({d}) := by decide +kernel\n", .{ try p.self(&.{0}, &.{}), try p.self(&.{1}, &.{}) });
    const dict = atg.controller.dictionary;
    var im = try dict.Image.init(a, dict.size);
    defer im.deinit();
    const id = try dict.number(parity.table);
    try w.writeAll("open AtgCheck.Feedback.Bridge.Dictionary\ndef digits : Fin 8 → Fin 3 := ![2,1,1,2,0,0,0,0]\n");
    try w.print("theorem pilot_rank : size = {d} ∧ (rank digits).val = {d} := by decide +kernel\n", .{ im.code.len, id });
    try w.writeAll("def cells : List Bool := [");
    for (im.code[16 * id ..][0..16], 0..) |b, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{}", .{b == 1});
    }
    try w.writeAll("]\ndef unpack (w : Fin 3 → Bool) := AtgCheck.Feedback.Bridge.sign (byte cells (2*(row w).val)) (byte cells (2*(row w).val+1))\n");
    try w.print("theorem pilot_rom : unpack ![false,false,false] = ({d}) ∧ unpack ![false,false,true] = ({d}) ∧ unpack ![true,false,false] = 0 := by decide +kernel\nend FinitePipeline\n", .{ try im.self(&.{parity}, &.{0}, &.{}), try im.self(&.{parity}, &.{1}, &.{}) });
}
