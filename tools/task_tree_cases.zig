//! Check every bit of a real dictionary key, a negative hit and a miss.
const std = @import("std");
const tt = @import("atg").task_tree;
pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    const nodes = [_]tt.Node{
        try tt.Tree.fromLeaf(.{ .legs = 2, .data = &.{ -1, -1, 1, 0 } }),
        try tt.Tree.fromLeaf(.{ .legs = 1, .data = &.{ 1, 1 } }),
        .{ .inputs = 1, .body = .{ .join = .{
            .summed = 1,
            .level = 1,
            .children = &.{
                .{ .root = 0, .fields = &.{ .{ .source = .argument }, .{ .source = .bound } } },
                .{ .root = 1, .fields = &.{.{ .source = .bound }} },
            },
        } } },
    };
    var p = try (tt.Tree{ .nodes = &nodes }).prepare(a, .{ .key_bits = 256, .scratch_bits = 16, .operations = 128 });
    defer p.deinit();
    var d = try tt.Dictionary.compile(a, &.{p}, .{ .rows = 2, .operations = 512, .vertices = 512 });
    defer d.deinit();
    const k = try p.key(a, &.{0});
    defer a.free(k);
    try w.writeAll(
        \\
        \\namespace TreeExample
        \\open AtgCheck.Tasks
        \\def l : Leaf := ⟨2,1,⟨[0,0],rfl⟩,true,⟨[some true,some true,some false,none],rfl⟩⟩
        \\def r : Leaf := ⟨1,1,⟨[0],rfl⟩,true,⟨[some false,some false],rfl⟩⟩
        \\def j : Join := (1,1,[[((false,false),0,1,0),((false,true),0,1,0)],[((false,true),0,1,0)]])
        \\def nodes : List Node := [(2,.inl l),(1,.inl r),(1,.inr j)]
        \\def keyFor (b : Bool) : Key := ⟨nodes, ⟨[b],rfl⟩⟩
        \\def keys := [keyFor false,keyFor true]
        \\def received : Bits := [
    );
    for (k, 0..) |b, i| {
        if (i != 0) try w.writeAll(",");
        try w.writeAll(if (b == 1) "true" else "false");
    }
    try w.print(
        \\]
        \\theorem framing : key.put (keyFor false) = received := by decide +kernel
        \\theorem size : (key.put (keyFor true)).length = {d} := by decide +kernel
        \\theorem entry0 : answer (keyFor false) = {d} := by decide +kernel
        \\theorem entry1 : answer (keyFor true) = {d} := by decide +kernel
        \\theorem query : (Trie.compile answer keys).scan received = {d} := by
        \\  rw [← framing, Trie.query answer (by simp [keys])]
        \\  exact entry0
        \\theorem missing : (Trie.compile answer keys).scan (received++[false]) = 0 := by
        \\  rw [Trie.correct,← framing]
        \\  exact overlong _ _ _ _ (by decide)
        \\end TreeExample
        \\
    , .{ p.keyBits(), try d.query(p, &.{0}), try d.query(p, &.{1}), d.lookup(k) });
}
