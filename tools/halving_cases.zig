//! Regenerate the graph and check every block and correction in Lean.
const std = @import("std");
const atg = @import("atg");
const h = atg.halving;
fn pair(comptime data: []const usize) atg.energy.Layout {
    return .{ .bases = 2, .lanes = data.len, .arcs = &.{
        .{ .from = 0, .to = 1, .shift = 0, .widths = data },
        .{ .from = 1, .to = 0, .shift = 0, .widths = data },
    } };
}

pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    const sub = [_]h.Substep{.{ .occurrences = &.{.{ .high = 1, .low = 1 }} }};
    const blocks = [_]h.Block{ .{ .after = pair(&.{8}), .substitutions = &sub }, .{ .after = pair(&.{4}), .substitutions = &sub } };
    const t = h.Search{ .reference = 64, .high = 8, .m = 1, .rule = .{ .numerator = 1, .denominator = 4, .precision = 5, .substeps_log = 1 }, .before = pair(&.{ 1, 1, 1, 1, 1, 1, 1, 1 }), .blocks = &blocks };
    var f = try t.find(a);
    defer f.deinit();
    try f.verify(a, t);
    try w.writeAll(
        \\
        \\namespace LoadCycle
        \\open AtgCheck.Halving
        \\def run : Trace :=
        \\
    );
    try w.writeAll("  ");
    try h.writeLean(a, w, t.rule, .{ .numerator = t.reference }, f.parameters.d, .{ .before = t.before, .regrouped = f.plan.layout, .m = t.m, .blocks = t.blocks[0..f.used] });
    try w.print(
        \\
        \\theorem decay : run.record.valid = true := by decide +kernel
        \\theorem charges : run.limits = true := by decide +kernel
        \\theorem cost : run.record.total = {d} := by decide +kernel
        \\theorem savings : 2*run.scale*run.record.total ≤ run.reference :=
        \\  (run.checked decay charges).1
        \\
    , .{f.receipt.after.total});
    const s = h.Schedule.init(h.structural(8, 8), 16, 13);
    try w.print(
        \\theorem calibration : Binary.structural 8 8 = {d} ∧ Binary.blocks {d} = {d} ∧
        \\    Binary.loss {d} 16 = {d} ∧ Binary.spread {d} 16 = {d} ∧
        \\    Binary.lanes {d} 16 = {d} ∧ Binary.precision {d} 16 13 = {d} := by decide +kernel
        \\end LoadCycle
        \\
    , .{ s.c, s.c, s.blocks, s.c, s.loss, s.c, s.spread, s.c, s.high_bits, s.c, s.precision });
}
