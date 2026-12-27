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

fn exportPlan(w: *std.Io.Writer, p: chain.Output) !void {
    try w.writeByte('(');
    for ([_]atg.factors.batch.Batch{ p.kept, p.discarded }, 0..) |bank, i| {
        if (i != 0) try w.writeByte(',');
        try w.writeByte('[');
        for (bank.buckets, 0..) |v, j| {
            if (j != 0) try w.writeByte(',');
            const img = v.program.image;
            try w.print("({d},[", .{img.steps});
            for (img.menus, 0..) |m, k| {
                if (k != 0) try w.writeByte(',');
                try w.writeByte('[');
                for (m.alternatives, 0..) |alt, l| {
                    if (l != 0) try w.writeByte(',');
                    try w.print("{d}", .{alt.active.len});
                }
                try w.writeByte(']');
            }
            try w.writeAll("])");
        }
        try w.writeByte(']');
    }
    try w.writeByte(')');
}

fn schedule(a: A, w: *std.Io.Writer, split: chain.Output) !void {
    var s = try source.compile(a, .{
        .bits = 2,
        .pins = &.{0},
        .copies = 1,
        .shifts = &.{ 0, 0 },
        .vertices = &.{
            .{ .ids = &.{ 0, 1 }, .data = &.{ 1, -1, 1, 1 } },
            .{ .ids = &.{1}, .data = &.{ 1, -1 } },
            .{ .ids = &.{}, .data = &.{1} },
            .{ .ids = &.{}, .data = &.{1} },
            .{ .ids = &.{}, .data = &.{1} },
            .{ .ids = &.{}, .data = &.{1} },
        },
    }, .{});
    defer s.deinit();
    const x = Input{ .view = s.view, .layout = s.layout };
    var base = try compile(a, x, &.{}, .{});
    defer base.deinit();
    const steps = [_]chain.Action{ .normalize, .compact };
    var r = try atg.factors.search.find(a, x, .{ .actions = &steps });
    defer r.deinit();
    try w.writeAll("\nnamespace ChainSchedule\nopen AtgCheck.Chain.Search\ndef start : Plan := ");
    try exportPlan(w, base);
    try w.writeAll("\ndef winner : Plan := ");
    try exportPlan(w, r.output);
    try w.writeAll("\ndef corrected : Plan := ");
    try exportPlan(w, split);
    try w.writeAll("\ndef choicesList : List Plan := [");
    for ([_][]const chain.Action{ &.{.normalize}, &.{.compact}, &.{ .normalize, .normalize }, &.{ .normalize, .compact }, &.{ .compact, .normalize }, &.{ .compact, .compact } }, 0..) |actions, i| {
        var candidate = try compile(a, x, actions, .{});
        defer candidate.deinit();
        if (i != 0) try w.writeByte(',');
        try exportPlan(w, candidate);
    }
    try w.writeAll("]\n");
    var y = try split.kept.contract(a, &.{0}, 1 << 38);
    defer y.deinit();
    var z = try split.discarded.contract(a, &.{0}, 1 << 38);
    defer z.deinit();
    try w.print("theorem chain_winner : best start choicesList = winner ∧ choicesList.length = {d} := by decide +kernel\n", .{r.attempted});
    try w.print("theorem chain_saving : cost start = {d} ∧ cost winner + {d} = cost start := by decide +kernel\n", .{ r.baseline, r.saved() });
    try w.print("theorem chain_work : cost corrected = {d} + {d} ∧ work corrected.2 = {d} := by decide +kernel\nend ChainSchedule\n", .{ y.work, z.work, z.work });
}

fn forced(a: A, w: *std.Io.Writer) !void {
    var s = try source.compile(a, .{
        .bits = 3,
        .pins = &.{0},
        .copies = 1,
        .shifts = &.{ 0, 0, 0 },
        .vertices = &.{
            .{ .ids = &.{1}, .data = &.{ 0, 1 } },
            .{ .ids = &.{ 1, 2 }, .data = &.{ 1, 0, 0, 1 } },
            .{ .ids = &.{ 0, 2 }, .data = &.{ 1, -1, -1, 1 } },
        },
    }, .{});
    defer s.deinit();
    const x = Input{ .layout = s.layout, .view = s.view };
    var p = try atg.factors.search.find(a, x, .{});
    defer p.deinit();
    try w.writeAll(
        \\
        \\namespace FrozenBits
        \\open AtgCheck.Chain.Search
        \\def sign (p q : Bool) : ℤ := if p == q then 1 else -1
        \\def entry (p : Bool) := ([false,true].map fun x =>
        \\  ([false,true].map fun y => if x && (x == y) then sign p y else 0).sum).sum
        \\
    );
    try w.writeAll("def reduced : Plan := ");
    try exportPlan(w, p.output);
    try w.print("\ntheorem frozen_cost : cost reduced + {d} = {d} ∧ {d} = 2 := by decide +kernel\n", .{ p.saved(), p.baseline, p.output.stats.frozen_bits });
    for ([_]u1{ 0, 1 }) |pin| {
        var y = try p.output.replay(a, x, &.{pin}, 1 << 24);
        defer y.deinit();
        if (p.output.kept.buckets.len != 1 or p.output.kept.buckets[0].exponent != 0 or y.discarded.paths != 0) return error.InvalidShape;
        const result = try p.output.kept.buckets[0].program.contract(a, &.{pin}, 1 << 24);
        try w.print("theorem frozen_pin{d} : entry {} = ({d}) ∧ cost reduced = {d} ∧ {d} = 1 := by decide +kernel\n", .{ pin, pin == 1, result.value, y.kept.work + y.discarded.work, y.kept.paths });
    }
    try w.writeAll("end FrozenBits\n");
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
    try schedule(a, w, result);
    try forced(a, w);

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
