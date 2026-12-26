//! Recheck mixed high/low selectors and both placement costs in Lean.
const std = @import("std");
const atg = @import("atg");
const hist = atg.histogram;
const Writer = std.Io.Writer;

fn numbers(w: *Writer, xs: []const usize) !void {
    try w.writeAll("![");
    for (xs, 0..) |x, i| {
        if (i > 0) try w.writeByte(',');
        try w.print("{d}", .{x});
    }
    try w.writeByte(']');
}

pub fn emit(a: std.mem.Allocator, w: *Writer) !void {
    const zero = [_]usize{0} ** 8;
    const cat = hist.Catalog{ .m = 4, .selector_bits = 2, .correction_bits = 2, .kinds = &.{
        .{ .class = .ordinary, .exponent = 1, .widths = &.{ 1, 2, 0, 1, 0, 0, 0, 0 } },
        .{ .class = .high, .exponent = 31, .widths = &zero },
        .{ .class = .ordinary, .exponent = -2, .widths = &.{ 0, 0, 0, 0, 1, 1, 2, 3 } },
        .{ .class = .low, .exponent = -17, .widths = &zero },
        .{ .class = .high, .exponent = 23, .widths = &zero },
    } };
    const seq = [_]usize{ 4, 0, 2, 1, 0, 3 };
    var h = try hist.Histogram.init(a, cat, &.{ 2, 1, 1, 1, 1 });
    defer h.deinit();
    const bits = try h.encode(a, &seq);
    defer a.free(bits);
    const row = try atg.shrink.Row.fromHistogram(h);
    const desc = atg.shrink_reports.Record{ .menu_index = 0, .pins = .{ 0, 0 }, .selector = h.selector, .templates = h.length, .exponent = h.exponent };
    const q = try desc.totals(row);
    try w.writeAll(
        \\
        \\namespace HistogramCheck
        \\open AtgCheck.Histogram
        \\def book : Catalog (Fin 5) (Fin 8) where
        \\  scale := 4
        \\  start := 2
        \\  extra := 2
        \\  tag := ![.ordinary,.high,.ordinary,.low,.high]
        \\  exponent := ![1,31,-2,-17,23]
        \\  data :=
        \\    ![![1,2,0,1,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,1,1,2,3],
        \\      ![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0]]
        \\theorem fits : Fits book.tag 2 2 := by constructor <;> decide +kernel
        \\def seq : Fin 6 → Fin 5 :=
    );
    try numbers(w, &seq);
    try w.writeAll("\ntheorem stored : ∀ i, counts seq i = (");
    try numbers(w, h.counts);
    try w.writeAll(" : Fin 5 → ℕ) i := by decide +kernel\ntheorem encoded : fits.code.pack (List.ofFn seq) = [");
    for (bits, 0..) |b, i| {
        if (i > 0) try w.writeByte(',');
        try w.writeAll(if (b == 1) "true" else "false");
    }
    try w.writeAll("] := by decide +kernel\ndef recd := summary book (counts seq)\n");
    try w.print("theorem cutoffs : (recd.high,recd.low,(recd.high+recd.low)^2) = ({d},{d},{d}) := by decide +kernel\n", .{ q.high, q.low, q.combined_squares });
    try w.print("theorem power : (recd.shift,recd.selector) = ({d},{d}) := by decide +kernel\n", .{ q.histogram, q.selector_bits });
    try w.writeAll("theorem full_width : ∀ i, recd.supply i = (");
    try numbers(w, h.widths);
    try w.writeAll(" : Fin 8 → ℕ) i := by decide +kernel\n");
    try w.print("theorem energy : (recd.first,recd.second) = ({d},{d}) := by decide +kernel\nend HistogramCheck\n\n", .{ q.keep_first, q.keep_second });
}
