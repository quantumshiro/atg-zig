//! Recheck every character of a short list computed by Zig.
const std = @import("std");
const bias = @import("atg").lanes.bias;

pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    var p = try bias.Advice.init(a, 256, 2);
    defer p.deinit();
    try p.check(a);
    try w.writeAll("\nnamespace ShearCheck\nopen AtgCheck AtgCheck.Walsh\ndef rows : List ℕ := [");
    for (0..p.count()) |i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{d}", .{try p.get(i)});
    }
    try w.print(
        \\]
        \\theorem peak : passes 8 rows {d} = true := by decide +kernel
        \\theorem good : Bias.Good {d} nonconstant (rows.map (unpack 8)) :=
        \\  certified peak (by decide +kernel)
        \\end ShearCheck
        \\
    , .{ p.peak, p.r });
}
