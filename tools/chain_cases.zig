//! Read both independent RAM images, including the first discarded
//! correction. The source has one positive and one negative entry.
const std = @import("std");
const atg = @import("atg");
const motif = atg.motif;
const source = atg.factors.source;
const A = std.mem.Allocator;
const chain = atg.factors.chain;
const Input = chain.Input;
const compile = chain.compile;
const Q = atg.Rational;
const Substitution = chain.Substitution;
const auto = Substitution{
    .extend = true,
    .bounds = .{ .m = 1, .j = Q.init(63, 32) catch unreachable, .c = Q.int(300) },
    .reports = .{ .fields = 1 << 18, .high = 32, .low = 32, .population = 64, .levels = 64, .exponent = 1000 },
};

fn sample(a: A) !source.Source {
    return source.compile(a, .{ .bits = 2, .pins = &.{0}, .vertices = &.{
        .{ .ids = &.{ 0, 1 }, .data = &.{ 1, 0, 0, -1 } },
        .{ .ids = &.{1}, .data = &.{ 1, 1 } },
    }, .copies = 1, .w = 1, .shifts = &.{ 0, 0 } }, .{ .padding = .{ .minimum = 2 } });
}

pub fn emit(a: A, w: *std.Io.Writer) !void {
    var s = try sample(a);
    defer s.deinit();
    const x = Input{ .layout = s.layout, .view = s.view, .exponent = -2 };
    const u: []const i8 = &.{1};
    const z: []const i8 = &.{ 1, 0 };
    const extra = motif.Term{ .exponent = -4, .maps = .{ .dense = .{ u, u, z, z, u, u } } };
    var correction = extra;
    correction.class = .low;
    correction.maps.dense[0] = &.{-1};
    var menu = try motif.Book.init(a, 1, 1, &.{.{
        .direction = .{ 0, 1 },
        .terms = &.{ motif.routed(.{ 0, 1 }, .m), extra, correction },
        .correction_bits = 0,
        .precision = .{ .width = 1, .high = 2, .low = 2, .extra = 2, .selector_bits = 1 },
    }}, .{});
    defer menu.deinit();
    var sub = auto;
    sub.reports.low = 0;
    sub.book = menu;
    var result = try compile(a, x, &.{ .{ .substitute = sub }, .normalize }, .{});
    defer result.deinit();

    try w.writeAll(
        \\
        \\namespace ChainCheck
        \\def price (row : ℤ × ℤ) := (row.1:ℚ)*2^row.2
        \\
    );
    for ([_]u1{ 0, 1 }) |pin| {
        for ([_]atg.factors.batch.Batch{ result.kept, result.discarded }, [_][]const u8{ "kept", "lost" }) |bank, name| {
            try w.print("def {s}{d} : List (ℤ × ℤ) := [", .{ name, pin });
            for (bank.buckets, 0..) |b, i| {
                const r = try b.program.contract(a, &.{pin}, 1 << 38);
                if (i > 0) try w.writeByte(',');
                try w.print("({d},{d})", .{ r.value, b.exponent });
            }
            try w.writeAll("]\n");
        }
    }
    try w.writeAll(
        \\theorem chain_kept : (kept0.map price).sum = 17/64 ∧ (kept1.map price).sum = -1/4 := by decide +kernel
        \\theorem chain_cut : (lost0.map price).sum = -1/64 ∧ (lost1.map price).sum = 0 := by decide +kernel
        \\theorem chain_positive : (kept0.map price).sum + (lost0.map price).sum = (2:ℚ)^(-2:ℤ) := by decide +kernel
        \\theorem chain_negative : (kept1.map price).sum + (lost1.map price).sum = -(2:ℚ)^(-2:ℤ) := by decide +kernel
        \\end ChainCheck
        \\
    );
}
