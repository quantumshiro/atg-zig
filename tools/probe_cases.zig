//! Kernel replays of the probe layout and exact grid arithmetic.
const std = @import("std");
const probe = @import("atg").potential.probes;
const Allocator = std.mem.Allocator;
const Writer = std.Io.Writer;

fn ratio(w: *Writer, name: []const u8, term: []const u8, v: probe.exact.Ratio) !void {
    // This small fixture has numerators and denominators fitting i128.
    const num = std.math.cast(i128, v.num) orelse return error.Overflow;
    const den = std.math.cast(i128, v.den) orelse return error.Overflow;
    try w.print("theorem {s} : {s} = ⟨{d},{d}⟩ := by decide +kernel\n", .{ name, term, num, den });
}

pub fn emit(a: Allocator, w: *Writer) !void {
    try w.writeAll(
        \\
        \\namespace ProbeReplay
        \\open AtgCheck.Probe AtgCheck.Probe.Exact
        \\
    );
    const profile = try probe.Blueprint.init(71, 1);
    const outer = try profile.counts(0);
    const center = try profile.counts(profile.levels);
    try w.print("theorem outer_shape : Subdivision.profile 1 71 0 = ⟨{d},{d},{d}⟩ := by decide +kernel\n", .{ outer.groups, outer.width, outer.positions });
    try w.print("theorem center_shape : Subdivision.profile 1 71 9 = ⟨{d},{d},{d}⟩ := by decide +kernel\n", .{ center.groups, center.width, center.positions });
    try w.print("theorem entire_bus : Ribbon.cost (Subdivision.levels 1) = {d} := by decide +kernel\n", .{try profile.ratio()});
    const wide = try probe.Blueprint.init(1_000_000, 112);
    if (!try probe.exact.large(wide, 1, 165)) return error.InvalidBudget;
    try w.writeAll(
        \\def largeSpec : Setup := ⟨1000000,112,7,165,1,1⟩
        \\theorem large_budget : largeSpec.Valid ∧ largeSpec.ample 1 := by decide +kernel
        \\
    );
    const grid = try probe.Grid.init(1, 1, 1, 7, 2);
    var e = try probe.Experiment.init(a, grid, .small, .{}, &.{ 1, 0 });
    defer e.deinit(a);
    try e.verifySamplers(a);
    try w.writeAll("def tape : List (ℕ × ℕ) := [");
    for (e.route.tiles, 0..) |pair, i| try w.print("{s}({d},{d})", .{ if (i == 0) "" else ",", pair.src, pair.dst });
    try w.writeAll(
        \\]
        \\def idSlot (u : Slot (Direct.size (N:=19) 2)) := 2*u.1.val+u.2.val
        \\noncomputable def straight := Direct.positions (N:=19) 9 (Equiv.swap (0 : Fin 2) 1)
        \\theorem all_tiles : tape = (List.finRange 2).flatMap (fun i =>
        \\    (List.finRange 19).map (fun j =>
        \\      (idSlot (straight.src (i,j)),idSlot (straight.dst (i,j))))) := by decide +kernel
        \\def sample : Setup := ⟨1,1,7,2,3,4⟩
        \\noncomputable def old : sample.Values 1 := sample.array 1 fun i => if i < 2 then 2 else (5*i+1)%9
        \\noncomputable def new : sample.Values 1 := sample.array 1 fun i => if i < 2 then 3 else (3*i+2)%9
        \\
    );
    var x: [78]u128 = undefined;
    var y: [78]u128 = undefined;
    for (&x, &y, 0..) |*u, *v, i| {
        u.* = if (i < 2) 2 else (5 * i + 1) % 9;
        v.* = if (i < 2) 3 else (3 * i + 2) % 9;
    }
    const s = probe.Scale{ .num = 3, .den = 4 };
    const r = try e.inspect(a, s, &x, &y);
    try ratio(w, "grid_value", "sample.potential old", r.value.value);
    try ratio(w, "grid_excess", "sample.excess old", r.value.excess);
    try ratio(w, "grid_loss", "sample.loss new old", r.value.divergence);
    try ratio(w, "grid_charge", "sample.margin 0 old new", r.value.margin);
    try ratio(w, "three_probes", "sample.margin 3 old new", (try grid.inspect(s, &x, &y, 3)).margin);
    try ratio(w, "signed_gradient", "sample.derivative old (.inr ((0,6),(false,0)))", try grid.gradient(14, x[14]));
    var marks: [38]?usize = undefined;
    try grid.marks(s, &x, &marks);
    try w.writeAll("def markedDirections : List (Option Bool) := [");
    for (marks, 0..) |m, i| try w.print("{s}{s}", .{ if (i == 0) "" else ",", if (m) |u| if (u == 0) "some false" else "some true" else "none" });
    try w.writeAll(
        \\]
        \\theorem all_marks : markedDirections = (List.finRange 2).flatMap (fun i =>
        \\    (List.finRange 19).map (fun j => (sample.mark old (i,j)).map Prod.fst)) := by decide +kernel
        \\#print axioms AtgCheck.Probe.Exact.Setup.verified
        \\#print axioms AtgCheck.Probe.Exact.Setup.loss_eq
        \\#print axioms AtgCheck.Probe.Exact.Setup.mark_eq
        \\#print axioms AtgCheck.Probe.Subdivision.work
        \\#print axioms AtgCheck.Probe.Subdivision.run_eq
        \\#print axioms AtgCheck.Probe.Subdivision.activated
        \\end ProbeReplay
        \\
    );
}
