//! Check an actual signed exterior sum against direct wire assignments.
const std = @import("std");
const atg = @import("atg");
const G = atg.program.Gate;
const p = atg.task_sum;
const emitSum = atg.lean_export.sparseSum;

pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    const base = atg.program.Program{ .bits = 2, .pins = &.{1}, .gates = &.{ G.equal(1, 0), G.sign(0) } };
    const req = atg.tasks.replicas.Request{ .program = base, .copies = 2, .interval = 1, .shifts = &.{ 1, 0 } };
    const b = atg.tasks.replicas.Budget{
        .plan = .{ .records = 256, .open_bits = 16, .message_bits = 16, .task_ports = 8, .task_work = 1024, .block_work = 2048, .key_bits = 256 },
        .lookup = .{ .key_bits = 256, .scratch_bits = 16, .operations = 256 },
        .advice = .{ .rows = 64, .vertices = 1024, .operations = 12000 },
    };
    var c = try atg.tasks.replicas.compile(a, req, b);
    defer c.deinit();
    var original = try base.replicate(a, 2, req.shifts);
    defer original.deinit();
    const signs = [_]p.Pick{
        .{ .output = 0, .entries = &.{0} },
        .{ .output = 0, .entries = &.{1} },
        .{ .output = 0, .entries = &.{2}, .negative = true },
    };
    const scalar = atg.program.Program{ .bits = 0, .pins = &.{}, .gates = &.{} };
    const j = [_]i64{ 0, 4096, -16384 };
    var ext: [3]p.Exterior = undefined;
    var phases: [3]p.substitution.Term = undefined;
    for (j, 0..) |k, i| {
        ext[i] = .{ .exponent = k, .sources = &.{original.program}, .linear = &signs };
        phases[i] = .{ .exponent = k, .exterior = scalar, .blocks = &.{} };
    }
    const problem = p.Problem{
        .output_bits = 0,
        .specs = &.{.{ .size = 256, .bases = &.{.{ .legs = 1, .intervals = 2 }}, .uniform_degree = 2 }},
        .exterior = &ext,
        .settings = &.{.{ .eta = 0, .exponent = 0, .blocks = &.{p.Block.replicas(c)} }},
        .limits = .{ .log_h = 10, .q = 1, .final = .{ .numerator = 2 }, .extra = 0, .operations = 100000, .tasks = b },
    };
    var out = try p.verify(a, problem, .{ .z = 1024, .factor = 512, .phases = &.{.{ .terms = &phases, .parameters = .{ .level = 2048, .u = 2048, .b = 1, .max_fee = 1, .delta = 1, .extra = 0 } }} });
    defer out.deinit();
    try w.writeAll(
        \\
        \\namespace TaskSumCheck
        \\open AtgCheck.Binary OAI.NumberTheory.HeckeWeil.Flats
        \\def row (x b : ℕ) : ℤ := if x = b then
        \\  ∏ i ∈ Finset.range 2, if b.testBit (i ^^^ 1) then -1 else 1
        \\  else 0
        \\def term (f : ℤ → ℤ) := ∑ b ∈ Finset.range 4, (f (row 0 b) + f (row 1 b) + f (-row 2 b))
        \\theorem panel_rows : (term id,term abs) = (1,3) := by decide +kernel
        \\theorem panel_before : AtgCheck.Binary.eq (terms [(term id,0),(term id,4096),(term id,-16384)])
    );
    try w.writeAll(" ");
    try emitSum(w, out.result.original.data[0]);
    try w.writeAll(" = true := by decide +kernel\ntheorem panel_after : AtgCheck.Binary.eq (integer (term id)) ");
    try emitSum(w, out.result.retained.data[0]);
    try w.writeAll(" = true := by decide +kernel\ntheorem panel_paths : AtgCheck.Binary.eq (integer (term abs)) ");
    try emitSum(w, out.result.paths.data[0]);
    try w.print(" = true := by decide +kernel\ntheorem panel_width : 2 = ({d}:ℕ) := by decide +kernel\ntheorem panel_split : AtgCheck.Binary.split 1024 0 ", .{out.result.peak_messages});
    try emitSum(w, out.result.original.data[0]);
    try w.writeAll(" ");
    try emitSum(w, out.result.retained.data[0]);
    try w.writeAll(" [] ");
    try emitSum(w, out.high.data[0]);
    try w.writeAll(" ");
    try emitSum(w, out.low.data[0]);
    try w.writeAll(
        \\ = true := by decide +kernel
        \\theorem panel_correct : Near 1024 (value (terms [(term id,0),(term id,4096),(term id,-16384)]))
        \\    (value (integer (term id))) := by
        \\  rw [eq_ok panel_before,eq_ok panel_after]
        \\  simpa only [value,sub_zero] using (split_ok panel_split).2.2.2.2
        \\end TaskSumCheck
        \\
    );
}
