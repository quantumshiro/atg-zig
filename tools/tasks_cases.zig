//! Check the generated replica plan against the ungrouped sum.
const std = @import("std");
const atg = @import("atg");
const G = atg.program.Gate;
const r = atg.tasks.replicas;

pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    const req = r.Request{
        .program = .{ .bits = 2, .pins = &.{1}, .gates = &.{ G.equal(1, 0), G.sign(0) } },
        .copies = 4,
        .interval = 2,
        .shifts = &.{ 3, 0 },
    };
    var c = try r.compile(a, req, .{
        .plan = .{ .records = 256, .open_bits = 16, .message_bits = 16, .task_ports = 8, .task_work = 1024, .block_work = 2048, .key_bits = 256 },
        .lookup = .{ .key_bits = 256, .scratch_bits = 16, .operations = 256 },
        .advice = .{ .rows = 64, .vertices = 1024, .operations = 12000 },
    });
    defer c.deinit();
    const res = try c.contract(a, &.{ 1, 0, 0, 0 }, 100000);
    const h = c.layout.messages[0].shift;
    const l = c.recipes[1].tree.nodes[0].body.leaf.shifts[0];
    var rows: [4]i8 = undefined;
    const v = try c.plan.evaluate(a, c.dictionary, &.{ 1, 0, 0, 0 }, &.{ 1, 0, 0, 0 }, &rows);
    try w.print(
        \\
        \\namespace ReplicaCheck
        \\open Finset
        \\def direct (b : ℕ) : ℤ := if b = 1 then
        \\  ∏ i ∈ range 4, if b.testBit (i ^^^ 3) then -1 else 1
        \\  else 0
        \\theorem accounting : 4 + 2*({d}:ℕ) = {d} ∧ ({d}:ℕ)=4 := by decide +kernel
        \\theorem split : (3:ℕ)/2 = {d} ∧ (3:ℕ)%2 = {d} := by decide +kernel
        \\theorem locations : (List.range 4).map (fun i => i ^^^ 3) =
        \\  (List.range 4).map (fun i => 2*((i/2) ^^^ {d}) + ((i%2) ^^^ {d})) := by decide +kernel
        \\theorem signs : ([{d},{d},{d},{d}] : List ℤ) = [1,1,1,-1] := by decide +kernel
        \\theorem accepted : direct 1 = {d} := by decide +kernel
        \\theorem enumeration : (2:ℕ)^4 = {d} := by decide +kernel
        \\theorem signed_sum : (∑ b ∈ range 16, direct b) = {d} := by decide +kernel
        \\theorem survivors : (∑ b ∈ range 16, |direct b|) = {d} := by decide +kernel
        \\end ReplicaCheck
        \\
    , .{ c.plan.report.traffic, c.plan.report.reads, c.plan.report.traffic, h, l, h, l, rows[0], rows[1], rows[2], rows[3], v, res.assignments, res.value, res.surviving });
}
