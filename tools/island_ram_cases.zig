//! Closed §11 obligations from the actual task plans, bytecode and guesses.
const std = @import("std");
const atg = @import("atg");
const A = std.mem.Allocator;
const Writer = std.Io.Writer;
const tasks = atg.tasks;
const tree = tasks.tree;
const cpu = atg.island_ram;

fn list(w: *Writer, items: anytype) !void {
    try w.writeByte('[');
    for (items, 0..) |v, i| {
        if (i != 0) try w.writeAll(", ");
        try w.print("{d}", .{v});
    }
    try w.writeByte(']');
}
const key_cap = tree.Limits{ .key_bits = 1024, .scratch_bits = 64, .operations = 1000 };
const task_cap = tasks.Limits{ .records = 4096, .open_bits = 4096, .message_bits = 4096, .task_ports = 4096, .task_work = 1 << 20, .block_work = 1 << 20, .key_bits = 1024 };
const dict_cap = tree.Advice{ .rows = 512, .operations = 1 << 20, .vertices = 1 << 16 };
const leaf = [_]tree.Node{.{ .inputs = 1, .body = .{ .leaf = .{ .legs = 1, .data = &.{ 1, -1 } } } }};
const line = tasks.Layout{ .tasks = 1, .q = 1, .messages = &.{}, .bases = &.{.{ .legs = 1, .owners = &.{0} }}, .positions = &.{.{ .task = 0, .recipe = 0, .fields = &.{.{ .port = .{ .open = .{ .base = 0, .leg = 0, .group = 0 } } }} }} };
const binary = [_]tree.Node{.{ .inputs = 2, .body = .{ .leaf = .{ .legs = 2, .data = &.{ 1, 0, -1, 1 } } } }};
const open1 = tasks.Binding{ .port = .{ .open = .{ .base = 0, .leg = 0, .group = 0 } } };
const open2 = tasks.Binding{ .port = .{ .open = .{ .base = 0, .leg = 1, .group = 0 } } };
const pair = tasks.Layout{ .tasks = 1, .q = 1, .messages = &.{}, .bases = &.{.{ .legs = 2, .owners = &.{0} }}, .positions = &.{.{ .recipe = 1, .task = 0, .fields = &.{ open1, open2 } }} };
const loop = tasks.Layout{ .tasks = 1, .q = 1, .messages = &.{.{ .from = 0, .to = 0, .widths = &.{1}, .padding = 3 }}, .bases = line.bases, .positions = &.{
    .{ .recipe = 1, .task = 0, .fields = &.{ open1, .{ .port = .{ .send = .{ .message = 0 } } } } },
    .{ .recipe = 0, .task = 0, .fields = &.{.{ .port = .{ .receive = .{ .message = 0 } } }} },
} };

fn rejected(a: A, w: *Writer, m: atg.ram.Machine, name: []const u8, old: []const u128, slot: usize, value: u128) !void {
    const z = try a.dupe(u128, old);
    defer a.free(z);
    z[slot] = value;
    if (try m.execute(a, z)) |t| {
        var trace = t;
        trace.deinit();
        return error.UnexpectedAcceptance;
    }
    try w.print("def bad_{s} := eval1 (tape2.set {d} {d})\n", .{ name, slot, value });
}

fn indirect(w: *Writer, path: cpu.Path) !void {
    const m = path.loaded.machine;
    const rows = path.trace.?.accesses;
    const base = 2 * m.code.len;
    var j = rows.len;
    while (j != 0 and rows[j - 1].address < base) j -= 1;
    if (j < 2) return error.InvalidTrace;
    const ptr = rows[j - 2];
    const final = rows[j - 1];
    if (ptr.address < base or ptr.before != final.address - base or ptr.write or final.write) return error.InvalidTrace;
    try w.print(
        \\def lastPointer := (Assembly.finish {d} rom (.initial 0, fun j => data1.getD j 0) tape2).2 {d}
        \\theorem pointer_read : lastPointer = {d} := by decide +kernel
        \\theorem cpu_indirect : lastPointer = {d} ∧ data1.getD lastPointer 0 = {d} := by rw [pointer_read]; decide +kernel
        \\
    , .{ m.bits, ptr.address - base, ptr.before, final.address - base, final.before });
}

pub fn emit(a: A, w: *Writer) !void {
    var keys = [_]tree.Prepared{ try (tree.Tree{ .nodes = &leaf }).prepare(a, key_cap), try (tree.Tree{ .nodes = &binary }).prepare(a, key_cap) };
    defer for (&keys) |*k| k.deinit();
    var d = try tree.Dictionary.compile(a, &keys, dict_cap);
    defer d.deinit();
    var f = try tasks.Plan.issue(a, pair, &keys, task_cap);
    defer f.deinit();
    var g = try tasks.Plan.issue(a, loop, &keys, task_cap);
    defer g.deinit();
    const fixed = cpu.Setting{ .plan = f, .external = &.{1}, .fixed = &.{.{ .physical = 0, .value = 1 }} };
    const blocks = [_]cpu.Block{.{ .settings = &.{ fixed, .{ .plan = g } } }};
    const cap = cpu.Limits{ .bits = 8 };
    var p = try cpu.Program.compile(a, &blocks, d, cap);
    defer p.deinit();
    try p.verify(a, &blocks, d, cap);
    var counter = try cpu.Counter.init(a, p.image.menus, 3);
    defer counter.deinit();
    const x = p.layout();
    try w.writeAll(
        \\
        \\namespace IslandRamCheck
        \\noncomputable section
        \\open AtgCheck.IslandRam
        \\def rom : ROM := [
    );
    for (p.image.code, 0..) |i, j| {
        if (j != 0) try w.writeAll(", ");
        const tag: u8 = @as(u8, @intFromEnum(i.op)) + if (i.indirect) @as(u8, 16) else 0;
        try w.print("({d},{d})", .{ tag, i.arg });
    }
    try w.print(
        \\]
        \\theorem image_bounds : rom.length = {d} ∧ 2*rom.length + {d} ≤ 2^{d} ∧ 4*{d} ≤ (2:ℕ)^{d} := by decide +kernel
        \\
    , .{ p.image.code.len, p.image.capacity, p.image.bits, p.image.steps, p.image.bits });
    for (0..2) |i| {
        const open = [_]u1{@intCast(i)};
        var loaded = try p.load(a, x, &open);
        defer loaded.deinit();
        try w.print("def data{d} : List ℕ := ", .{i});
        try list(w, loaded.machine.input);
        try w.print("\ndef eval{d} (v : Tape) := Assembly.result {d} rom (fun j => data{d}.getD j 0) v\n", .{ i, p.image.bits, i });
        const entries = 3;
        var observed: [entries]i8 = undefined;
        var planned: [entries]i8 = undefined;
        if (counter.count != entries) return error.InvalidCount;
        for (0..entries) |j| {
            const choices = try counter.at(p.image.menus, j);
            var path = try p.run(a, &open, choices);
            defer path.deinit();
            try path.verify(a, p, x, &open, choices);
            const result = try cpu.evaluate(a, &blocks, d, &open, choices);
            if (path.sign() != result) return error.InvalidSign;
            if (i == 1 and j == 2) {
                const pos = p.image.menus[0].alternatives[1].guesses[0];
                const m = path.loaded.machine;
                try rejected(a, w, m, "setting", path.guesses, 0, 2);
                try rejected(a, w, m, "pad", path.guesses, pos, path.guesses[pos] | 1);
                try rejected(a, w, m, "other", path.guesses, 1, 1);
                try rejected(a, w, m, "late", path.guesses, m.steps - 1, 1);
                try indirect(w, path);
            }
            if (i == 0) {
                try w.print("def tape{d} : Tape := ", .{j});
                try list(w, path.guesses);
                try w.writeByte('\n');
            }
            observed[j] = path.sign();
            planned[j] = result;
        }
        const total = try p.contract(a, &open, 3 * p.image.steps);
        try w.print("def scores{d} : List ℤ := ", .{i});
        try w.print("[eval{d} tape0, eval{d} tape1, eval{d} tape2]", .{ i, i, i });
        try w.print("\ntheorem replay_{d} : scores{d} = ", .{ i, i });
        try list(w, &observed);
        try w.writeAll(" := by decide +kernel\n");
        for (planned, 0..) |expected, j| try w.print("theorem branch_{d}_{d} : scores{d}.getD {d} 0 = ({d}:ℤ) := by rw [replay_{d}]; decide +kernel\n", .{ i, j, i, j, expected, i });
        try w.print("theorem totals_{d} : scores{d}.sum = ({d}:ℤ) ∧ (scores{d}.map (|·|)).sum = {d} ∧ scores{d}.length = {d} := by rw [replay_{d}]; decide +kernel\n", .{ i, i, total.value, i, total.surviving, i, total.assignments, i });
    }
    try w.writeAll(
        \\def diagnostics := [bad_setting, bad_pad, bad_other, bad_late, eval1 tape2]
        \\theorem invalid_tapes : diagnostics = [0, 0, 0, 0, -1] := by decide +kernel
        \\theorem cpu_bad_setting : diagnostics.getD 0 1 = 0 := by rw [invalid_tapes]; decide +kernel
        \\theorem cpu_bad_pad : diagnostics.getD 1 1 = 0 := by rw [invalid_tapes]; decide +kernel
        \\theorem cpu_bad_other : diagnostics.getD 2 1 = 0 := by rw [invalid_tapes]; decide +kernel
        \\theorem cpu_bad_late : diagnostics.getD 3 1 = 0 := by rw [invalid_tapes]; decide +kernel
        \\#print axioms AtgCheck.IslandRam.Collection.uniform
        \\#print axioms AtgCheck.IslandRam.Collection.compile
        \\#print axioms AtgCheck.IslandRam.Assembly.correct
        \\#print axioms AtgCheck.IslandRam.Bus.value
        \\#print axioms AtgCheck.IslandRam.Batch.Fits.evaluate
        \\#print axioms AtgCheck.IslandRam.Cells.Assignment.equivalent
        \\#print axioms AtgCheck.IslandRam.complete
        \\#print axioms AtgCheck.IslandRam.initial
        \\#print axioms AtgCheck.IslandRam.launch
        \\end
        \\end IslandRamCheck
        \\
    );
}
