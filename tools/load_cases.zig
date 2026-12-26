//! A failing prefix, an equality at the slice boundary and the first pass.
const std = @import("std");
const atg = @import("atg");
const reports = atg.load_reports;
pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    const sparse = [_]usize{4} ** 8 ++ [_]usize{0} ** 24;
    const empty = [_]usize{0} ** 32;
    const g = atg.energy.Layout{ .bases = 2, .lanes = 32, .arcs = &.{
        .{ .from = 0, .to = 1, .shift = 0, .widths = &sparse },
        .{ .from = 1, .to = 0, .shift = 0, .widths = &empty },
    } };
    const p = atg.lanes.Parameters{ .reference = 64, .d = 2, .r = 8, .high = 32, .tight = true };
    var arcs: [2]reports.Arc = undefined;
    const h = try reports.Header.from(g, 0, p, &arcs);
    const l = reports.Limits{ .stripes = 32 * 31 * 2 * 8, .visits = 32 * 31 * 2 * 32, .fields = 64 };
    var tau = try reports.Local.generate(a, h, g, l);
    defer tau.deinit();
    var xi = try tau.summarize(a, h, l);
    defer xi.deinit();
    var chosen = try tau.issue(a, h, l, xi);
    defer chosen.deinit();
    const audit = try tau.verify(a, h, l, xi, g, chosen);
    const k = chosen.report.tested;
    try w.writeAll(
        \\
        \\namespace LoadChoice
        \\open AtgCheck.Repack.Grid
        \\
    );
    for ([_]usize{ 0, k - 1 }) |i| {
        try w.print("def rows{d} : Fin 2 → Report 8 := ![", .{i});
        for (tau.base, 0..) |b, v| {
            if (v != 0) try w.writeByte(',');
            try w.print("⟨{d},{d},![", .{ b.sum, b.squares });
            const j = i * h.bases + v;
            for (tau.stripes[j * p.r ..][0..p.r], 0..) |x, m| {
                if (m != 0) try w.writeByte(',');
                try w.print("{d}", .{x});
            }
            try w.print("],{d}⟩", .{tau.raw[j]});
        }
        const q = xi.scores[i];
        try w.print("]\ntheorem raw{d} : Score.summarize rows{d} ![{d},{d}] {d} {d} = ⟨{d},{d}⟩ := by decide +kernel\n", .{ i, i, chosen.group_sizes[0], chosen.group_sizes[1], h.width, p.reference, q.exceptional, q.centered });
    }
    const bad = @as(u256, p.exceptionFactor()) * h.bases * p.d * p.d * p.r * p.r;
    const energy = @as(u256, p.centeredFactor()) * h.width * h.width * audit.squares;
    try w.writeAll("def tested : List Score := [");
    for (xi.scores[0..k], 0..) |q, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("⟨{d},{d}⟩", .{ q.exceptional, q.centered });
    }
    try w.print("]\ntheorem prefix_rows : tested = List.replicate 32 (Score.summarize rows0 ![8,8] 32 64) ++ [Score.summarize rows32 ![8,8] 32 64] := by decide +kernel\ntheorem selected : Score.first {d} {d} {d} tested = some ({d},⟨{d},{d}⟩) := by decide +kernel\nend LoadChoice\n\n", .{ p.high, bad, energy, k, chosen.report.exceptional_count, chosen.report.centered_times_h2 });
}
