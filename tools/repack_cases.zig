//! Certify a mixed route with 8 source bits, active trees and padded cuts.
const std = @import("std");
const atg = @import("atg");

pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    const heavy = [_]usize{ 6, 0, 0, 0 };
    const zero = [_]usize{0} ** 4;
    const one = [_]usize{ 0, 1, 0, 0 };
    var edges: [8]atg.energy.Arc = undefined;
    for (&edges, 0..) |*edge, i| {
        const v = i % 4;
        edge.* = .{ .from = v, .to = (v + 1) % 4, .shift = i % 4, .widths = if (i == 0) &heavy else if (v == 2) &one else &zero };
    }
    const old = atg.energy.Layout{ .bases = 4, .lanes = 4, .arcs = &edges };
    const p = atg.lanes.Parameters{ .reference = 32, .high = 4, .d = 2, .r = 4, .tight = true };
    var x = try atg.lanes.choose(a, old, 0, p);
    defer x.deinit();
    const o = atg.repack.Options{ .cut_padding = 6 };
    var result = try atg.repack.compile(a, old, 0, p, x, o);
    defer result.deinit();

    var bits = try atg.repack.wiring(a, result, old, 0, p, x, o, 150);
    defer bits.deinit();
    try w.print(
        \\
        \\namespace RepackCheck
        \\open AtgCheck.Repack
        \\open scoped Classical
        \\abbrev Source := Fin {d}
        \\abbrev Wires := Fin {d}
        \\def roots : Wires → Option Source := ![
    , .{ bits.first.len, bits.origin.len });
    for (bits.origin, 0..) |opt, i| {
        if (i != 0) try w.writeByte(',');
        if (opt) |v| try w.print("some {d}", .{v}) else try w.writeAll("none");
    }
    try w.writeAll("]\ndef decoder : Source → Wires := ![");
    for (bits.first, 0..) |v, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{d}", .{v});
    }
    try w.writeAll(
        \\]
        \\def route : Pad Source Wires where
        \\  origin := roots
        \\  first := decoder
        \\  cover := by decide +kernel
        \\theorem preserves (F : (Source → ZMod 2) → ℤ) :
        \\    (∑ y : Wires → ZMod 2, if route.consistent y then F (route.pull y) else 0) =
        \\      ∑ x, F x := route.contraction F
        \\end RepackCheck
        \\
    );
}
