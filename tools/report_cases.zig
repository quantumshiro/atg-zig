//! Replay the actual binary guard and trace tables with a Lean evaluator.
const std = @import("std");
const atg = @import("atg");
const reports = atg.controller.reports;
const factor = atg.controller.factor;
const Writer = std.Io.Writer;

fn packedWord(bits: []const u1) u64 {
    var word: u64 = 0;
    for (bits, 0..) |bit, i| word |= @as(u64, bit) << @intCast(i + 1);
    return word;
}

fn tables(w: *Writer, name: []const u8, gates: []const factor.Check, rails: usize, shared: usize) !void {
    try w.print("def {s} : List Gate := [", .{name});
    for (gates, 0..) |g, i| {
        if (i != 0) try w.writeByte(',');
        try w.writeByte('(');
        for (g.fields) |f| {
            const pin = switch (f) {
                .zero => 0,
                .rail => |n| 1 + n,
                .shared => |n| 1 + rails + n,
                .private => |n| 1 + rails + shared + n,
            };
            try w.print("{d},", .{pin});
        }
        var mask: u8 = 0;
        for (g.table, 0..) |v, k| {
            if (v != 0 and v != 1) return error.InvalidGate;
            mask |= @as(u8, @intCast(v)) << @intCast(k);
        }
        try w.print("{d})", .{mask});
    }
    try w.writeAll("]\n");
}

pub fn emit(a: std.mem.Allocator, w: *Writer) !void {
    try w.writeAll(
        \\
        \\namespace FiniteReport
        \\open AtgCheck.Feedback.Bridge
        \\abbrev Gate := ℕ × ℕ × ℕ × ℕ
        \\def run (gates : List Gate) (word : ℕ) := gates.all fun (i,j,k,t) =>
        \\  t.testBit (4*(word.testBit i).toNat + 2*(word.testBit j).toNat + (word.testBit k).toNat)
        \\
    );
    var plan = try atg.controller.auto.Plan.compile(a, .{
        .rails = 1,
        .source = &.{ 0, 0 },
        .settings = &.{},
        .catalog = .{
            .selectors = &.{.{ .word = .{ .length = 0, .value = 0 }, .exponent = 0 }},
            .descriptors = &.{.{ .word = .{ .length = 0, .value = 0 }, .exponent = 0 }},
            .width = 2,
            .pins = &.{ .{ .source = 0 }, .{ .source = 1 } },
        },
        .graph = .{ .bits = 4, .pins = &.{ 0, 1, 2, 3 }, .gates = &.{ .equal(0, 2), .equal(1, 3) } },
    }, .{});
    defer plan.deinit();
    if (plan.settings.len != 2) return error.InvalidSize;
    for (plan.settings, [_][]const u8{ "termA", "termB" }) |setting, name| {
        const task = setting.task;
        if (task.bits != 4 or task.gates.len != 2 or setting.exponent != 0 or setting.key.old != 0) return error.InvalidGate;
        var checks: [2]factor.Check = undefined;
        for (task.gates, &checks) |g, *check| {
            var fields: [3]factor.Ref = undefined;
            for (fields[0..g.arity], g.ids[0..g.arity]) |*dst, pin| dst.* = .{ .rail = pin };
            check.* = try factor.Check.gate(g, fields[0..g.arity]);
        }
        try tables(w, name, &checks, 4, 0);
    }
    try w.writeAll(
        \\def covered (x : ℕ) := (run termA (2*x)).toNat + (run termB (2*x)).toNat
        \\theorem cover_all : (List.range 16).all (fun x => covered x == (decide (x / 4 = x % 4)).toNat) = true := by decide
        \\theorem cover_count : ((List.range 16).filter fun x => covered x = 1).length = 4 := by decide
        \\
    );
    try parity(a, w);
    var idx = try reports.Index.init(a, &.{ 0, 0, 0 }, &.{0}, 0, .{});
    defer idx.deinit();
    var guards: [4]factor.Check = undefined;
    try idx.writeGuards(&guards);
    try tables(w, "guards", &guards, 0, idx.width());
    try w.writeAll("def packets : List ℕ := [");
    var shared: [5]u1 = undefined;
    for (idx.matches, 0..) |pair, i| {
        if (i != 0) try w.writeByte(',');
        try idx.encode(pair, &shared);
        try w.print("{d}", .{packedWord(&shared)});
    }
    try w.writeAll(
        \\]
        \\theorem packet_count : ((List.range 32).filter (fun n => run guards (2*n))).length = 3 := by decide
        \\theorem packet_exact : packets.Nodup ∧ packets.all (run guards) = true := by decide
        \\
    );
    // Rank and coordinate parity together require four independent inputs.
    var truth: [24]u1 = undefined;
    for (&truth, 0..) |*v, i| v.* = @truncate(@popCount(i % 8) + @as(usize, i / 8));
    var c = try reports.Circuit.compile(a, idx, .{ .rails = 3, .values = &truth }, .{});
    defer c.deinit();
    try tables(w, "program", c.checks, c.rails, c.shared);
    const trace = try a.alloc(u1, c.private);
    defer a.free(trace);
    if (c.rails + c.shared + c.private >= 64) return error.InvalidSize;
    for (0..3) |i| {
        try idx.writeRank(i, &shared);
        for (0..8) |x| {
            const rail = [_]u1{ @truncate(x >> 2), @truncate(x >> 1), @truncate(x) };
            try c.trace(&rail, &shared, trace);
            const packet = packedWord(&rail) | (packedWord(&shared) << 3) | (packedWord(trace) << 8);
            const answer = try c.execute(a, &rail, &shared, .{});
            const tag = i * 8 + x;
            try w.print("theorem report_row_{d} : run program {d} = {s} ∧ run program {d} = decide (({d} + {d} + {d} + {d} : ℕ) % 2 = 1) := by decide\n", .{ tag, packet, if (answer == 1) "true" else "false", packet, i, rail[0], rail[1], rail[2] });
            if (tag == 1) {
                const bad = packet ^ (1 << 9);
                try w.print("theorem report_trace : run program {d} = false := by decide\n", .{bad});
            }
        }
    }
    var v = try atg.wide.Sum.fromAtom(a, .{ .m = -37, .exp = 0 });
    defer v.deinit(a);
    try w.writeAll("def extracted : List Bool := [");
    for (0..14) |i| {
        if (i != 0) try w.writeByte(',');
        const digit = try atg.controller.digit.coefficient(v, -3, @as(i64, @intCast(i)) - 6);
        try w.print("{}", .{digit == 1});
    }
    try w.writeAll(
        \\]
        \\theorem report_negative : extracted = (List.range 14).map (Dyadic.residue 6 4 (Dyadic.lift 6 (-3) (-37))).toNat.testBit := by decide
        \\end FiniteReport
        \\
    );
}

// The zero tape condition in Rig.sampled leaves exactly one port word.
// Here we evaluate the resulting Boolean graph for each source word.
fn parity(a: std.mem.Allocator, w: *Writer) !void {
    const label = atg.controller.side.Label{ .word = .{ .length = 0, .value = 0 }, .exponent = 0 };
    const input = atg.controller.model.Model{
        .rails = 1,
        .source = &.{ 0, 0, 0 },
        .settings = &.{},
        .catalog = .{ .selectors = &.{label}, .descriptors = &.{label}, .width = 3, .pins = &.{ .{ .source = 0 }, .{ .source = 1 }, .{ .source = 2 } } },
        .graph = .{ .bits = 5, .pins = &.{ 0, 1, 2, 3, 4 }, .gates = &.{try atg.program.Gate.init(&.{ 2, 3, 4 }, &.{ 0, 1, 1, 0, 1, 0, 0, 1 })} },
    };
    var p = try atg.controller.auto.Plan.compile(a, input, .{});
    defer p.deinit();
    var rows = try atg.controller.auto.Plan.compile(a, input, .{ .lowering = .words });
    defer rows.deinit();
    if (rows.settings.len != 4) return error.InvalidGate;
    for (rows.settings, [_][]const u8{ "oddA", "oddB", "oddC", "oddD" }) |setting, name| {
        if (setting.task.gates.len != 3 or setting.exponent != 0 or setting.key.old != 0) return error.InvalidGate;
        var ops: [3]factor.Check = undefined;
        for (&ops, setting.task.gates) |*op, pin| {
            if (pin.arity != 1) return error.InvalidGate;
            op.* = try factor.Check.gate(pin, &.{.{ .rail = pin.ids[0] }});
        }
        try tables(w, name, &ops, 5, 0);
    }

    if (p.settings.len != 1 or p.settings[0].task.gates.len != 1 or p.settings[0].exponent != 0) return error.InvalidGate;
    const g = p.settings[0].task.gates[0];
    if (g.arity != 3) return error.InvalidGate;
    var fields: [3]factor.Ref = undefined;
    for (&fields, g.ids) |*dst, pin| dst.* = .{ .rail = pin };
    try tables(w, "parityGate", &.{try factor.Check.gate(g, &fields)}, 5, 0);
    try w.writeAll(
        \\def wordSum (x : ℕ) := ([oddA,oddB,oddC,oddD].map (fun g => (run g x).toNat)).sum
        \\theorem words_match : (List.range 32).all (fun x => wordSum (2*x) == (run parityGate (2*x)).toNat) = true := by decide
        \\
    );
    for (0..8) |x| {
        const src = [_]u1{ @truncate(x >> 2), @truncate(x >> 1), @truncate(x) };
        var r = try p.evaluate(a, &src, .{});
        defer r.deinit();
        try r.verify(a, try p.model(&src), .{});
        var expanded = try rows.evaluate(a, &src, .{});
        defer expanded.deinit();
        try expanded.verify(a, try rows.model(&src), .{});
        for (r.reduced, expanded.reduced) |lhs, rhs| if (!try lhs.eql(a, rhs)) return error.InvalidReport;
        const expected = @popCount(x) % 2;
        var value = try atg.wide.Sum.fromAtom(a, .{ .m = expected, .exp = 0 });
        defer value.deinit(a);
        for (r.reduced) |entry| if (!try entry.eql(a, value)) return error.InvalidReport;
        try w.print("theorem sample_parity_{d} : (run parityGate {d}).toNat = {d} ∧ ({d}+{d}+{d} : ℕ) % 2 = {d} := by decide\n", .{ x, packedWord(&src) << 2, expected, src[0], src[1], src[2], expected });
    }
}
