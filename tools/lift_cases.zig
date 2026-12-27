//! Independently recover all path weights from the transmitted relay forest.
const std = @import("std");
const atg = @import("atg");
const graph = atg.factors.graph;

pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    const l = atg.energy.Layout{ .bases = 2, .lanes = 2, .arcs = &.{
        .{ .from = 0, .to = 1, .widths = &.{ 0, 1 }, .shift = 0 },
        .{ .from = 0, .to = 1, .widths = &.{ 0, 0 }, .shift = 0 },
        .{ .from = 1, .to = 0, .widths = &.{ 0, 0 }, .shift = 0 },
        .{ .from = 1, .to = 0, .widths = &.{ 0, 0 }, .shift = 0 },
    } };
    const limits = (graph.Limits{}).lookup;
    var unit = try atg.task_truth.compile(a, 0, &.{1}, limits);
    defer unit.deinit();
    var sign = try atg.task_truth.compile(a, 1, &.{ 1, -1 }, limits);
    defer sign.deinit();
    var accept = try atg.task_truth.compile(a, 1, &.{ 1, 1 }, limits);
    defer accept.deinit();
    var g = try graph.fromLayout(a, l, .{ .legs = &.{ 0, 0 }, .sites = &.{ 0, 1, 0, 2 }, .recipes = &.{ unit.prepared, sign.prepared, accept.prepared } }, .{});
    defer g.deinit();
    var r = try atg.factors.lift.restoreDegree(a, l, g.view, .{}, .{});
    defer r.deinit();
    if (r.wiring.origin.len != 3 or r.wiring.first.len != 1) return error.InvalidShape;
    var term = try atg.factors.terminal.compile(a, &.{.{ .view = r.view, .cuts = r.boundary }}, .{});
    defer term.deinit();
    var ram = try term.program(a, 0, .{});
    defer ram.deinit();
    const result = try ram.contract(a, &.{}, 1 << 24);
    try w.print(
        \\
        \\namespace LiftCheck
        \\open AtgCheck.Tasks AtgCheck.Repack
        \\def route : Pad (Fin 1) (Fin 3) where
        \\  origin := ![some {d},some {d},some {d}]
        \\  first := ![{d}]
        \\  cover := by decide +kernel
        \\def parentMap : Fin 3 → Fin 3 := ![{d},{d},{d}]
        \\def heights : Fin 3 → ℕ := ![{d},{d},{d}]
        \\theorem oriented : ∀ j, Relay.edge route parentMap heights j = true := by decide +kernel
        \\def forest := Relay.certify route parentMap heights oriented
        \\def observed : Fin 8 → ℤ := ![
    , .{ r.wiring.origin[0].?, r.wiring.origin[1].?, r.wiring.origin[2].?, r.wiring.first[0], r.forest.parent[0], r.forest.parent[1], r.forest.parent[2], r.forest.depth[0], r.forest.depth[1], r.forest.depth[2] });
    for (0..8) |i| {
        const bits = [_]u1{ @truncate(i), @truncate(i >> 1), @truncate(i >> 2) };
        const z = try r.view.evaluate(a, &.{}, &bits);
        if (i > 0) try w.writeByte(',');
        try w.print("{d}", .{z});
    }
    try w.print(
        \\]
        \\def word (i : Fin 8) (j : Fin 3) := i.val.testBit j.val
        \\theorem weights : ∀ i, observed i = if (∀ j, word i j = word i (parentMap j)) then (if word i (route.first 0) then -1 else 1) else 0 := by decide +kernel
        \\theorem signed : (List.ofFn observed).sum = ({d}:ℤ) := by decide +kernel
        \\theorem paths : (List.ofFn (fun i => |observed i|)).sum = ({d}:ℤ) := by decide +kernel
        \\end LiftCheck
        \\
    , .{ result.value, result.surviving });
}
