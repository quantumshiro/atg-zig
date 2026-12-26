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
        \\
    );
    const tree = atg.tasks.tree;
    const recipes_source = [_][2]tree.Node{ sign(0), sign(2), sign(6) };
    var recipes: [3]tree.Prepared = undefined;
    var done: usize = 0;
    defer for (recipes[0..done]) |*item| item.deinit();
    const budget = atg.tasks.replicas.Budget{
        .plan = .{ .records = 4000, .open_bits = 128, .message_bits = 512, .task_ports = 128, .task_work = 2048, .block_work = 20000, .key_bits = 256 },
        .lookup = .{ .key_bits = 256, .scratch_bits = 128, .operations = 200 },
        .advice = .{ .rows = 256, .vertices = 10000, .operations = 100000 },
    };
    for (&recipes_source, &recipes) |*ns, *y| {
        y.* = try (tree.Tree{ .nodes = ns }).prepare(a, budget.lookup);
        done += 1;
    }
    const input = atg.tasks.grouped.Input{ .legs = &.{ 0, 0, 0, 0 }, .sites = &.{ 2, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1 }, .recipes = &recipes };
    var c = try atg.tasks.grouped.compile(a, old, 0, p, x, o, result, input, budget);
    defer c.deinit();
    try c.forest.check(bits);
    try w.writeAll("def parentMap : Wires → Wires := ![");
    for (c.forest.parent, 0..) |v, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{d}", .{v});
    }
    try w.writeAll("]\ndef heights : Wires → ℕ := ![");
    for (c.forest.depth, 0..) |v, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{d}", .{v});
    }
    const actual = try c.plan.contract(a, c.dictionary, &.{}, 20000000);
    try w.print(
        \\]
        \\theorem falls : ∀ j, 0 < heights j → heights (parentMap j) < heights j := by decide +kernel
        \\theorem links_ok : ∀ j, AtgCheck.Tasks.Relay.edge route parentMap heights j = true := by decide +kernel
        \\def forest := AtgCheck.Tasks.Relay.certify route parentMap heights links_ok
        \\theorem via_tasks (F : (Source → ZMod 2) → ℤ) :
        \\    (∑ y : Wires → ZMod 2, if forest.linked y then F (route.pull y) else 0) =
        \\      ∑ x, F x := forest.contraction F
        \\theorem shared_bits : 2*{d} = {d} ∧ {d}+{d}+(8:ℕ) = 150 := by decide +kernel
        \\theorem all_paths : (2:ℤ)^8 = {d} ∧ (2:ℕ)^8 = {d} := by decide +kernel
        \\end RepackCheck
        \\
    , .{ c.plan.report.traffic, c.plan.report.reads, c.plan.report.padding, c.relays, actual.value, actual.surviving });
}

fn sign(n: usize) [2]atg.tasks.tree.Node {
    return .{
        .{ .inputs = 1, .body = .{ .leaf = .{ .legs = 1, .data = &.{ 1, -1 } } } },
        .{ .inputs = n, .body = .{ .join = .{ .children = if (n == 0)
            &.{.{ .root = 0, .fields = &.{.{ .source = .zero }} }}
        else
            &.{.{ .root = 0, .fields = &.{.{ .source = .argument }} }} } } },
    };
}
