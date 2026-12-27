//! Check a self-loop, its copy path and the first low-bit replica leaf.
const std = @import("std");
const atg = @import("atg");
const src = atg.factors.source;

pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    var s = try src.compile(a, .{
        .bits = 3,
        .copies = 2,
        .w = 2,
        .pins = &.{1},
        .shifts = &.{ 1, 0, 0 },
        .vertices = &.{.{ .ids = &.{ 0, 1, 0 }, .data = &.{ 1, 0, -1, 0, 0, 1, 0, -1 } }},
    }, .{});
    defer s.deinit();
    const f = s.view.recipes[s.view.sites[0].recipe];
    const bits = try f.key(a, &.{ 0, 1, 1, 1, 1, 1 });
    defer a.free(bits);
    try w.writeAll(
        \\
        \\namespace SourceCase
        \\open AtgCheck AtgCheck.Tasks Finset
        \\def row : Leaf := ⟨3,2,⟨[0,0,1],rfl⟩,true,⟨[some false,none,none,some false,some true,none,none,some true],rfl⟩⟩
        \\def request : Key := ⟨[(6,.inl row)],⟨[false,true,true,true,true,true],rfl⟩⟩
        \\def encoded : Bits := [
    );
    for (bits, 0..) |x, i| {
        if (i != 0) try w.writeByte(',');
        try w.writeAll(if (x == 1) "true" else "false");
    }
    try w.writeAll(
        \\]
        \\theorem source_header : key.put request = encoded := by decide +kernel
        \\def source (i : Fin 6) : Option (Fin 4) := some (![
    );
    for (s.wiring.origin, 0..) |o, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{d}", .{o.?});
    }
    try w.writeAll("] i)\ndef back : Fin 4 → Fin 6 := ![");
    for (s.wiring.first, 0..) |j, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{d}", .{j});
    }
    try w.writeAll("]\ndef parent : Fin 6 → Fin 6 := ![");
    for (s.forest.parent, 0..) |j, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{d}", .{j});
    }
    try w.writeAll("]\ndef depth : Fin 6 → ℕ := ![");
    for (s.forest.depth, 0..) |j, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{d}", .{j});
    }
    const y = try s.view.contract(a, &.{ 0, 1 }, 1 << 16);
    try w.print(
        \\]
        \\def pad : Repack.Pad (Fin 4) (Fin 6) := ⟨source,back,by decide +kernel⟩
        \\theorem source_copy : ∀ i, Relay.edge pad parent depth i = true := by decide +kernel
        \\def links := Relay.certify pad parent depth source_copy
        \\def term (i : ℕ) : ℤ := if i.testBit 0 = i.testBit 1 then -1 else 0
        \\theorem source_word : answer request = {d} := by decide +kernel
        \\theorem source_size : 2^6 = ({d}:ℕ) := by decide +kernel
        \\theorem source_total : (∑ i ∈ range 16, term i) = ({d}:ℤ) := by decide +kernel
        \\theorem source_paths : (∑ i ∈ range 16, |term i|) = ({d}:ℤ) := by decide +kernel
        \\
    , .{ try s.evaluate(a, &.{ 0, 1 }, &.{ 1, 1, 0, 1 }), y.assignments, y.value, y.surviving });
    const ab = atg.factors.pad.Stub{ .from = 0, .to = 1 };
    const ba = atg.factors.pad.Stub{ .from = 1, .to = 0 };
    var p = try atg.factors.pad.complete(a, 3, &.{ ab, ba, ba, ab }, .{});
    defer p.deinit();
    try w.print(
        \\def missing : Fin 3 → ℕ := ![2,2,4]
        \\theorem source_rotation : Regular.offset missing missing = {d} := by decide +kernel
        \\theorem source_degree : ({d},{d}) = (4,8) := by decide +kernel
        \\end SourceCase
        \\
    , .{ p.rotation, p.degree, p.extra.len });
}
