//! Recover a rounded six-site map from the Zig selectors, including
//! the individual signed images before and after the two cutoffs.
const std = @import("std");
const atg = @import("atg");
const motif = atg.motif;
const W = std.Io.Writer;
const sum = atg.lean_export.wideSum;

pub fn emit(a: std.mem.Allocator, w: *W) !void {
    var map: [64]i8 = undefined;
    for (&map, 0..) |*v, i| v.* = @intFromBool(if (i / 32 == i % 2) (i / 2) % 16 < 3 else i >= 32);
    const eq: []const i8 = &.{ 1, 0, 0, 1 };
    const row = motif.search.Candidate{ .width = 1, .widths = .{ 4, 0, 1, 0, 0, 0, 0, 1 }, .local = .{ &@as([16]i8, @splat(1)), &.{1}, &map, eq, eq, &.{1} } };
    const p = motif.search.Problem{ .direction = .{ 0, 1 }, .candidates = &.{row}, .budget = .{ .width = 1, .high = 1, .low = 1, .extra = 2, .selector_bits = 1 } };
    var b = try motif.search.solve(a, 1, 1, &.{p}, .{});
    defer b.deinit();
    try w.writeAll(
        \\
        \\namespace MotifCase
        \\open AtgCheck.Motif.Select
        \\def scalar (row : ℤ × ℤ × ℕ) : ℚ := (row.1:ℚ) * 2^row.2.1
        \\def image (i : ℕ) : ℚ := if i = 0 ∨ i = 3 then 3 else if i = 2 then 16 else 0
        \\def full (i : ℕ) : ℚ := if i = 0 ∨ i = 3 then 1 else 0
        \\
    );
    for (0..4) |i| {
        const x = motif.Ends{ .a = &.{}, .b = &.{}, .c = &.{@truncate(i / 2)}, .d = &.{@truncate(i)} };
        var r = try motif.replay(a, b, x, .{ .high = 0, .low = 0 });
        defer r.deinit();
        try w.print("def rows{d} : List (ℤ × ℤ × ℕ) := [", .{i});
        const kinds = b.menu.entries[0].catalog.kinds;
        const counts = try a.alloc(usize, kinds.len);
        defer a.free(counts);
        @memset(counts, 0);
        for (kinds, 0..) |k, j| {
            counts[j] = 1;
            var o = try motif.Occurrence.init(a, b, 0, .{ 0, 1 }, counts, .{});
            defer o.deinit();
            const result = try motif.contract(a, o, x, 1 << 28);
            if (j != 0) try w.writeByte(',');
            try w.print("({d},{d},{d})", .{ result.value, o.exponent, @intFromEnum(k.class) });
            counts[j] = 0;
        }
        try w.print("]\ntheorem motif_ordinary_{d} : ((rows{d}.filter (fun x => x.2.2 == 0)).map scalar).sum = image {d} * (3/8) := by decide +kernel\n", .{ i, i, i });
        try w.print("theorem motif_identity_{d} : (rows{d}.map scalar).sum = full {d} := by decide +kernel\n", .{ i, i, i });
        try w.print("theorem motif_sums_{d} : (full {d}, image {d} * (3/8), full {d} - image {d} * (3/8)) = (", .{ i, i, i, i, i });
        try sum(w, r.full);
        try w.writeByte(',');
        try sum(w, r.kept);
        try w.writeByte(',');
        try sum(w, r.discarded);
        try w.writeAll(") := by decide +kernel\n");
    }
    var k = motif.routed(.{ 1, 0 }, .m);
    k.exponent = -1;
    var two = try motif.Book.init(a, 1, 1, &.{.{ .direction = .{ 1, 0 }, .terms = &.{ k, k } }}, .{});
    defer two.deinit();
    var z = try motif.replay(a, two, .{ .a = &.{1}, .b = &.{1}, .c = &.{}, .d = &.{} }, .{});
    defer z.deinit();
    try w.print(
        \\theorem motif_counted : (3,2^2,2^2*2^4,2^2) = ({d},{d},{d},{d}) := by decide +kernel
        \\end MotifCase
        \\
    , .{ z.profiles, z.orders, z.assignments, z.surviving });
}
