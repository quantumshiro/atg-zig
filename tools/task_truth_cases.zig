//! A genuine two-level split. Check serialized nodes against the Lean compiler.
const std = @import("std");
const atg = @import("atg");

pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    var data: [32]i8 = @splat(1);
    data[7] = 0;
    data[19] = -1;
    var p = try atg.task_truth.compile(a, 5, &data, .{ .operations = 1 << 20, .scratch_bits = 1 << 14, .key_bits = 1 << 14 });
    defer p.deinit();
    var dict = try atg.task_tree.Dictionary.compile(a, &.{p.prepared}, .{ .rows = 32, .operations = 1 << 25, .vertices = 1 << 17 });
    defer dict.deinit();
    const x = [_]u1{ 1, 0, 0, 1, 1 };
    const bits = try p.prepared.key(a, &x);
    defer a.free(bits);
    try w.writeAll(
        \\
        \\namespace TruthExample
        \\open AtgCheck.Tasks
        \\def f (i : ℕ) : Digit := if i = 7 then none else some (i == 19)
        \\def k := Truth.encode (Truth.compile 5 f) [true,false,false,true,true] rfl
        \\def wire : Bits := [
    );
    for (bits, 0..) |bit, i| {
        if (i > 0) try w.writeAll(",");
        try w.writeAll(if (bit == 0) "false" else "true");
    }
    try w.print(
        \\]
        \\theorem truth_framing : key.put k = wire := by decide +kernel
        \\theorem truth_size : (Truth.compile 5 f).nodes.length = {d} := by decide +kernel
        \\theorem truth_signed : numeral (f (address [true,false,false,true,true])) = {d} := by decide +kernel
        \\theorem truth_zero : numeral (f (address [false,false,true,true,true])) = {d} := by decide +kernel
        \\theorem truth_hit : (Trie.compile answer [k]).scan wire = {d} := by
        \\  rw [← truth_framing]
        \\  exact (Truth.query 5 f [true,false,false,true,true] rfl [k] (List.mem_singleton_self _)).trans (by decide)
        \\end TruthExample
        \\
    , .{ p.prepared.tree.nodes.len, try dict.query(p.prepared, &x), try dict.query(p.prepared, &.{ 0, 0, 1, 1, 1 }), dict.lookup(bits) });
}
