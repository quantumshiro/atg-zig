//! Replay the complete setting family, with the offsets read from the
//! subtree bindings of an actual nonzero digit, in the Lean kernel.
const std = @import("std");
const atg = @import("atg");
const energy = atg.energy;
const motif = atg.motif;
const graph = atg.factors.graph;
const fuse = atg.factors.fusion;
pub fn emit(a: std.mem.Allocator, out: *std.Io.Writer) !void {
    const n = try atg.slots.Shape.minimum(2);
    const w = try a.alloc(usize, n);
    defer a.free(w);
    @memset(w, 0);
    const empty = try a.dupe(usize, w);
    defer a.free(empty);
    w[0] = 1;
    var arcs: [4]energy.Arc = undefined;
    for (&arcs, 0..) |*arc, i| arc.* = .{ .from = i / 2, .to = (i / 2) ^ 1, .shift = i, .widths = if (i == 0) w else empty };
    const g = energy.Layout{ .bases = 2, .lanes = n, .arcs = &arcs };
    var cfg = fuse.Config{
        .bounds = .{ .m = 1, .j = try atg.Rational.init(63, 32), .c = atg.Rational.int(300) },
        .reports = .{ .fields = 1 << 18, .high = 32, .low = 32, .population = 64, .levels = 64, .exponent = 1000 },
    };
    cfg.exponent = -9;
    const truth = atg.task_truth;
    var unit = try truth.compile(a, 0, &.{1}, cfg.graph.lookup);
    defer unit.deinit();
    var start = try truth.compile(a, 2, &.{ 1, 1, -1, -1 }, cfg.graph.lookup);
    defer start.deinit();
    var end = try truth.compile(a, 1, &.{ 1, 1 }, cfg.graph.lookup);
    defer end.deinit();
    var store = try graph.Store.init(a);
    defer store.deinit();
    const sites = try store.mem().alloc(graph.Site, 2 * n);
    @memset(sites, .{ .open = &.{}, .recipe = 0 });
    sites[0] = .{ .open = &.{0}, .recipe = 1 };
    sites[n].recipe = 2;
    const before = try graph.assemble(store.mem(), 2, n, 2, sites, &.{ unit.prepared, start.prepared, end.prepared }, &.{.{ .arc = 0, .from = 0, .to = n, .width = 1 }}, cfg.graph);
    // The unobserved AM bit gives the product a factor two. Its low
    // digit is zero for every assignment. Both copies have weight 1/4.
    const eq: []const i8 = &.{ 1, 0, 0, 1 };
    const k = motif.Term{ .widths = .{ 0, 1, 1, 0, 0, 0, 0, 1 }, .exponent = -2, .maps = .{ .dense = .{ &.{ 1, 1 }, &.{1}, eq, eq, &.{ 1, 0, 0, 1, 1, 0, 0, 1 }, &.{1} } } };
    var b = try motif.Book.init(a, 1, 1, &.{.{ .direction = .{ 0, 1 }, .terms = &.{ k, k } }}, .{});
    defer b.deinit();
    var family = try atg.factors.generate(a, g, before, b, cfg, .{});
    defer family.deinit();
    // Lexicographic count vectors start with (0, 1). The second
    // numbered term has selector 01 at all four local edges.
    const group = family.groups[0];
    const term = family.terms[group.first + 1];
    try family.check(a, group.first + 1, g, before, b, cfg);
    var trace = try atg.factors.trace.issue(a, before, group.stage, term.view, b, .{ .counts = group.counts, .levels = term.levels }, cfg);
    defer trace.deinit();
    try out.print(
        \\
        \\namespace FactorCase
        \\open AtgCheck.Fusion
        \\def slots : Fin {d} → Option (Fin {d}) := ![
    , .{ trace.index.len, trace.origin.len });
    for (trace.index, 0..) |q, i| {
        if (i != 0) try out.writeByte(',');
        if (q) |j| try out.print("some {d}", .{j}) else try out.writeAll("none");
    }
    try out.print("]\ndef back : Fin {d} → Fin {d} := ![", .{ trace.origin.len, trace.index.len });
    for (trace.origin, 0..) |v, i| {
        if (i != 0) try out.writeByte(',');
        try out.print("{d}", .{v});
    }
    try out.print("]\ndef bits : Fin {d} → Bool := ![", .{trace.fixed.len});
    for (trace.fixed, 0..) |v, i| {
        if (i != 0) try out.writeByte(',');
        try out.writeAll(if (v == 0) "false" else "true");
    }
    try out.print(
        \\]
        \\theorem fusion_checked : Address.check slots back := by unfold Address.check; decide +kernel
        \\def placement := Address.checked fusion_checked bits
        \\theorem fusion_both : ∀ x i, placement.cast x (back i) = x i := fun x i => placement.undo x i
        \\theorem fusion_constants : (List.ofFn bits).count true = 4 := by decide +kernel
        \\theorem fusion_card : (2,2*4*2,8,9,2,2) = ({d},{d},{d},{d},{d},{d}) := by decide +kernel
        \\def value (x : ℤ × ℤ) := (x.1:ℚ)*2^x.2
        \\
    , .{ family.groups.len, family.terms.len, trace.children, trace.shared, group.stage.accounting.halves, group.stage.accounting.internal });
    var terminal = try atg.factors.terminal.fromFamily(a, family, true, .{});
    defer terminal.deinit();
    var batch = try atg.factors.batch.compile(a, terminal, .{});
    defer batch.deinit();
    try batch.verify(a, terminal, .{});
    for ([_]u1{ 0, 1 }) |bit| {
        try out.print("def rows{d} : List (ℤ × ℤ) := [", .{bit});
        var surviving: u128 = 0;
        for (family.terms, 0..) |v, i| {
            const y = try v.view.contract(a, &.{bit}, 1 << 30);
            if (i != 0) try out.writeByte(',');
            try out.print("({d},{d})", .{ y.value, v.exponent });
            surviving += y.surviving;
        }
        const x = try before.contract(a, &.{bit}, 1 << 30);
        try out.print(
            \\]
            \\theorem fusion_sum{d} : (rows{d}.map value).sum = ({d}:ℚ)*2^(-9:ℤ) := by decide +kernel
            \\theorem fusion_paths{d} : (rows{d}.map (fun x => x.1.natAbs)).sum = {d} := by decide +kernel
            \\
        , .{ bit, bit, x.value, bit, bit, surviving });
        try out.print("def ram{d} : List (ℤ × ℤ) := [", .{bit});
        var paths: u128 = 0;
        for (batch.buckets, 0..) |row, j| {
            const r = try row.program.contract(a, &.{bit}, 1 << 36);
            paths += r.surviving;
            if (j != 0) try out.writeByte(',');
            try out.print("({d},{d})", .{ r.value, row.exponent });
        }
        try out.print(
            \\]
            \\theorem fusion_ram{d} : (ram{d}.map value).sum = (rows{d}.map value).sum := by decide +kernel
            \\theorem fusion_support{d} : (rows{d}.map (fun x => x.1.natAbs)).sum = {d} := by decide +kernel
            \\
        , .{ bit, bit, bit, bit, bit, paths });
    }
    try out.writeAll("end FactorCase\n");
}
