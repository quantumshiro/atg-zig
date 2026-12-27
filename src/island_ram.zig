//! Exact finite implementation of §11 after the task plans are fixed.
//! Compile independent local menus into a sequence of signed graph-block
//! computations, then use one tagged processor for every descriptor.
const std = @import("std");
const A = std.mem.Allocator;
const tasks = @import("tasks.zig");
const tree = tasks.tree;
const plan = @import("island_ram_plan.zig");
const image = @import("island_ram_code.zig");
const machine = @import("island_ram_machine.zig");
const net = @import("island_ram_hardware.zig");

pub const Setting = plan.Setting;
pub const Fixed = plan.Fixed;
pub const Block = plan.Block;
pub const Choice = plan.Choice;
pub const Limits = plan.Limits;
pub const Statistics = plan.Statistics;
pub const evaluate = plan.evaluate;
pub const Menu = image.Menu;
pub const Branch = image.Branch;
pub const Program = machine.Program;
pub const Layout = machine.Layout;
pub const Path = machine.Path;
pub const Loaded = machine.Loaded;
pub const Selection = machine.Selection;
pub const Counter = machine.Counter;
pub const Hardware = net.Hardware;
pub const Proof = net.Proof;
const stage_api = @import("island_ram_stage.zig");
pub const Descriptor = stage_api.Descriptor;
pub const Stage = stage_api.Stage;
pub const Entry = stage_api.Entry;
pub const Trace = stage_api.Trace;

const t = std.testing;
const key_cap = tree.Limits{ .key_bits = 1024, .scratch_bits = 64, .operations = 1000 };
const task_cap = tasks.Limits{ .records = 4096, .open_bits = 4096, .message_bits = 4096, .task_ports = 4096, .task_work = 1 << 20, .block_work = 1 << 20, .key_bits = 1024 };
const dict_cap = tree.Advice{ .rows = 512, .operations = 1 << 20, .vertices = 1 << 16 };
const leaf = [_]tree.Node{.{ .inputs = 1, .body = .{ .leaf = .{ .legs = 1, .data = &.{ 1, -1 } } } }};
const line = tasks.Layout{ .tasks = 1, .q = 1, .messages = &.{}, .bases = &.{.{ .legs = 1, .owners = &.{0} }}, .positions = &.{.{ .task = 0, .recipe = 0, .fields = &.{.{ .port = .{ .open = .{ .base = 0, .leg = 0, .group = 0 } } }} }} };
const tiny = Limits{ .bits = 5 };

fn simple(a: A) !void {
    var keys = [_]tree.Prepared{try (tree.Tree{ .nodes = &leaf }).prepare(a, key_cap)};
    defer keys[0].deinit();
    var d = try tree.Dictionary.compile(a, &keys, dict_cap);
    defer d.deinit();
    var x = try tasks.Plan.issue(a, line, &keys, task_cap);
    defer x.deinit();
    const blocks = [_]Block{.{ .settings = &.{.{ .plan = x }} }};
    var p = try Program.compile(a, &blocks, d, tiny);
    defer p.deinit();
    try t.expectEqual(1, p.image.stats.pins);
    try t.expectEqual(2, p.image.stats.table_words);
    try t.expectEqual(1, p.image.stats.tables);
    try t.expectEqual(8, p.image.steps);
    const choices = [_]Choice{.{ .setting = 0 }};
    var r = try p.run(a, &.{1}, &choices);
    defer r.deinit();
    try t.expectEqual(-1, r.sign());
    try r.verify(a, p, p.layout(), &.{1}, &choices);
    const total = try p.contract(a, &.{1}, 8);
    try t.expectEqual(-1, total.value);
}

test "island_ram projects a signed table and executes in five-bit words" {
    try t.checkAllAllocationFailures(t.allocator, simple, .{});
}

test "island_ram fixes the shared hardware first and checks the signed path" {
    const a = t.allocator;
    const x = Layout{ .pins = 1, .shape = .{ .bits = 5, .code = 9, .data = 4, .capacity = 5, .steps = 8 } };
    var h = try x.hardware(a, .{ .height = 6, .width = 7 }, .{ .wires = 2_000_000, .gates = 1_000_000, .incidences = 500_000 });
    defer h.deinit();
    var keys = [_]tree.Prepared{try (tree.Tree{ .nodes = &leaf }).prepare(a, key_cap)};
    defer keys[0].deinit();
    var d = try tree.Dictionary.compile(a, &keys, dict_cap);
    defer d.deinit();
    var b = try tasks.Plan.issue(a, line, &keys, task_cap);
    defer b.deinit();
    const blocks = [_]Block{.{ .settings = &.{.{ .plan = b }} }};
    var p = try Program.compile(a, &blocks, d, tiny);
    defer p.deinit();
    try p.verify(a, &blocks, d, tiny);
    try t.expectError(error.OperationBudgetExceeded, p.contract(a, &.{1}, 7));
    try t.expect(std.meta.eql(x, p.layout()));
    try t.expectEqual(1, h.block.hardware.pins.len);
    try t.expectEqual(109, h.block.settings.len);
    const picks = [_]Choice{.{ .setting = 0 }};
    var v = (try h.prove(a, p, &.{1}, &picks)).?;
    defer v.deinit();
    try t.expectEqual(-1, try v.check(a, h, p, &.{1}, &picks));
    try t.expectEqual(0, try h.score(a, p, &.{0}, v.path));
    v.path[h.block.settings[0]] ^= 1;
    try t.expectError(error.InvalidCircuit, v.check(a, h, p, &.{1}, &picks));
}

const binary = [_]tree.Node{.{ .inputs = 2, .body = .{ .leaf = .{ .legs = 2, .data = &.{ 1, 0, -1, 1 } } } }};
const open1 = tasks.Binding{ .port = .{ .open = .{ .base = 0, .leg = 0, .group = 0 } } };
const open2 = tasks.Binding{ .port = .{ .open = .{ .base = 0, .leg = 1, .group = 0 } } };
const pair = tasks.Layout{ .tasks = 1, .q = 1, .messages = &.{}, .bases = &.{.{ .legs = 2, .owners = &.{0} }}, .positions = &.{.{ .recipe = 1, .task = 0, .fields = &.{ open1, open2 } }} };
const loop = tasks.Layout{ .tasks = 1, .q = 1, .messages = &.{.{ .from = 0, .to = 0, .widths = &.{1}, .padding = 3 }}, .bases = line.bases, .positions = &.{
    .{ .recipe = 1, .task = 0, .fields = &.{ open1, .{ .port = .{ .send = .{ .message = 0 } } } } },
    .{ .recipe = 0, .task = 0, .fields = &.{.{ .port = .{ .receive = .{ .message = 0 } } }} },
} };

test "island_ram dispatches independent alternatives, canonical messages and table signs" {
    const a = t.allocator;
    var keys = [_]tree.Prepared{ try (tree.Tree{ .nodes = &leaf }).prepare(a, key_cap), try (tree.Tree{ .nodes = &binary }).prepare(a, key_cap) };
    defer for (&keys) |*k| k.deinit();
    var d = try tree.Dictionary.compile(a, &keys, dict_cap);
    defer d.deinit();
    var f = try tasks.Plan.issue(a, pair, &keys, task_cap);
    defer f.deinit();
    var g = try tasks.Plan.issue(a, loop, &keys, task_cap);
    defer g.deinit();
    const fixed = Setting{ .plan = f, .external = &.{1}, .fixed = &.{.{ .physical = 0, .value = 1 }} };
    const options = [_]Setting{ fixed, .{ .plan = g }, fixed };
    const blocks = [_]Block{ .{ .settings = &options }, .{ .settings = options[0..2] } };
    const cap = Limits{ .bits = 10 };
    var p = try Program.compile(a, &blocks, d, cap);
    defer p.deinit();
    const img = p.image;
    try t.expectEqual(2, img.stats.tables);
    try t.expectEqual(6, img.stats.table_words);
    try t.expectEqual(2, img.stats.message_words);
    try t.expectEqual(2, img.stats.active);
    try t.expectEqual(img.data.len + 2, img.capacity);
    try t.expectEqual(0, img.menus[1].offset);
    try p.verify(a, &blocks, d, cap);
    var e = try Counter.init(a, img.menus, 12);
    defer e.deinit();
    try t.expectEqual(12, e.count);
    for (0..4) |i| {
        const open = [_]u1{ @truncate(i >> 1), @truncate(i) };
        var sum: i128 = 0;
        var count: u128 = 0;
        for (0..12) |j| {
            const picks = try e.at(img.menus, j);
            const answer = try evaluate(a, &blocks, d, &open, picks);
            var r = try p.run(a, &open, picks);
            defer r.deinit();
            try t.expectEqual(answer, r.sign());
            try r.verify(a, p, p.layout(), &open, picks);
            sum += answer;
            count += @abs(answer);
        }
        const total = try p.contract(a, &open, 12 * img.steps);
        try t.expectEqual(sum, total.value);
        try t.expectEqual(count, total.surviving);
        try t.expectEqual(12, total.assignments);
    }
    const bad = [_]Choice{ .{ .setting = 1, .shared = &.{ 0, 1, 0 } }, .{ .setting = 0 } };
    var rejected = try p.run(a, &.{ 1, 1 }, &bad);
    defer rejected.deinit();
    try t.expect(rejected.trace == null);
    try t.expectError(error.InvalidPadding, p.decode(a, p.layout(), rejected.guesses));
    try rejected.verify(a, p, p.layout(), &.{ 1, 1 }, &bad);
    var ok = try p.run(a, &.{ 1, 1 }, &.{ .{ .setting = 1, .shared = &.{ 1, 0, 0 } }, .{ .setting = 0 } });
    defer ok.deinit();
    try t.expectEqual(-1, ok.sign());
    const m = ok.loaded.machine;
    const step = img.menus[0].alternatives[1].guesses[0];
    ok.guesses[step] |= 1;
    try t.expect(try m.execute(a, ok.guesses) == null);
    try t.expectError(error.InvalidPadding, p.decode(a, p.layout(), ok.guesses));
    ok.guesses[step] ^= 1;
    ok.guesses[0] = 3;
    try t.expect(try m.execute(a, ok.guesses) == null);
    try t.expectError(error.InvalidChoice, p.decode(a, p.layout(), ok.guesses));
    ok.guesses[0] = 1;
    ok.guesses[1] = 1;
    try t.expect(try m.execute(a, ok.guesses) == null);
    try t.expectError(error.InvalidGuesses, p.decode(a, p.layout(), ok.guesses));
    try t.expectError(error.TableLimit, Program.compile(a, &blocks, d, .{ .table_words = 5 }));
    try t.expectError(error.WordTooSmall, Program.compile(a, &blocks, d, tiny));
    try t.expectError(error.QueryLimit, Program.compile(a, &blocks, d, .{ .queries = 1 }));
    try t.expectError(error.DataLimit, Program.compile(a, &blocks, d, .{ .data = 0 }));
    try t.expectError(error.CapacityLimit, Program.compile(a, &blocks, d, .{ .capacity = 1 }));
    try t.expectError(error.StepLimit, Program.compile(a, &blocks, d, .{ .steps = 1 }));
    try t.expectError(error.CodeLimit, Program.compile(a, &blocks, d, .{ .code = 1 }));
    try t.expectError(error.MessageLimit, Program.compile(a, &blocks, d, .{ .messages = 1 }));
    try t.expectError(error.ReadLimit, Program.compile(a, &blocks, d, .{ .reads = 1 }));
    try t.expectError(error.SettingLimit, Program.compile(a, &blocks, d, .{ .settings = 1 }));
    try t.expectError(error.PinLimit, Program.compile(a, &blocks, d, .{ .pins = 1 }));
    var missing = try tree.Dictionary.compile(a, keys[0..1], dict_cap);
    defer missing.deinit();
    try t.expectError(error.MissingRecipe, Program.compile(a, &blocks, missing, cap));
    const padding = @constCast(g.padding);
    padding[0] = 0;
    try t.expectError(error.InvalidPadding, Program.compile(a, &blocks, d, cap));
}

test "island_ram unaligned queries and permutations with more than 128 logical pins" {
    const a = t.allocator;
    var keys = [_]tree.Prepared{ try (tree.Tree{ .nodes = &leaf }).prepare(a, key_cap), try (tree.Tree{ .nodes = &binary }).prepare(a, key_cap) };
    defer for (&keys) |*k| k.deinit();
    var d = try tree.Dictionary.compile(a, &keys, dict_cap);
    defer d.deinit();
    var f = try tasks.Plan.issue(a, pair, &keys, task_cap);
    defer f.deinit();
    const straight = Block{ .settings = &.{.{ .plan = f }} };
    const swap = Block{ .settings = &.{.{ .plan = f, .external = &.{ 1, 0 } }} };
    var blocks: [75]Block = @splat(straight);
    blocks[6] = swap;
    const choices: [75]Choice = @splat(.{ .setting = 0 });
    var open: [150]u1 = @splat(0);
    open[13] = 1;
    open[16] = 1;
    open[148] = 1;
    for ([_]u8{ 17, 32, 127, 128 }) |bits| {
        var p = try Program.compile(a, &blocks, d, .{ .bits = bits });
        defer p.deinit();
        try t.expectEqual(1, p.image.stats.tables);
        try t.expect(p.image.stats.spans > blocks.len);
        var r = try p.run(a, &open, &choices);
        defer r.deinit();
        try t.expectEqual(-1, r.sign());
        try t.expectEqual(try evaluate(a, &blocks, d, &open, &choices), r.sign());
        const total = try p.contract(a, &open, 1000);
        try t.expectEqual(-1, total.value);
    }
    try t.expectError(error.InvalidPlacement, Program.compile(a, &.{.{ .settings = &.{.{ .plan = f, .external = &.{ 0, 0 } }} }}, d, .{}));
    try t.expectError(error.InvalidPinCount, Program.compile(a, &.{.{ .settings = &.{.{ .plan = f, .external = &.{0} }} }}, d, .{}));
}

test "island_ram distinguishes empty sums from the empty product" {
    const a = t.allocator;
    var d = try tree.Dictionary.compile(a, &.{}, dict_cap);
    defer d.deinit();
    var one = try Program.compile(a, &.{}, d, tiny);
    defer one.deinit();
    var zero = try Program.compile(a, &.{.{ .settings = &.{}, .pins = 3 }}, d, tiny);
    defer zero.deinit();
    try t.expectEqual(1, (try one.contract(a, &.{}, 1)).value);
    try t.expectEqual(0, (try zero.contract(a, &.{ 1, 1, 0 }, 0)).assignments);
    try t.expectError(error.InvalidPinCount, Program.compile(a, &.{.{ .settings = &.{} }}, d, tiny));
}

test "island_ram ordinary stage settings bind two programs across two cells before choosing pins" {
    const a = t.allocator;
    const positive = [_]tree.Node{.{ .inputs = 1, .body = .{ .leaf = .{ .legs = 1, .data = &.{ 1, 1 } } } }};
    var neg = [_]tree.Prepared{try (tree.Tree{ .nodes = &leaf }).prepare(a, key_cap)};
    defer neg[0].deinit();
    var pos = [_]tree.Prepared{try (tree.Tree{ .nodes = &positive }).prepare(a, key_cap)};
    defer pos[0].deinit();
    var d = try tree.Dictionary.compile(a, &.{ neg[0], pos[0] }, dict_cap);
    defer d.deinit();
    var f = try tasks.Plan.issue(a, line, &neg, task_cap);
    defer f.deinit();
    var g = try tasks.Plan.issue(a, line, &pos, task_cap);
    defer g.deinit();
    var p = try Program.compile(a, &.{.{ .settings = &.{.{ .plan = f }} }}, d, tiny);
    defer p.deinit();
    var q = try Program.compile(a, &.{.{ .settings = &.{.{ .plan = g }} }}, d, tiny);
    defer q.deinit();
    const rows = [_]Descriptor{
        .{ .programs = &.{ p, q }, .order = &.{ 1, 0 }, .exponent = 2 },
        .{ .programs = &.{ p, q }, .order = &.{ 0, 1 }, .exponent = 0 },
    };
    var s = try Stage.compile(a, &rows, 1, .{ .height = 6, .width = 7 }, .{ .wires = 2_000_000, .gates = 1_000_000, .incidences = 500_000 });
    defer s.deinit();
    try s.verify(a, &rows);
    const open = [_]u1{ 1, 0 };
    var value = try s.entry(a, &rows, &open, 32);
    defer value.deinit();
    try t.expectEqual(3, (try value.value.toDyadic()).m);
    try t.expectEqual(1, value.surviving.valuation().?);
    try t.expectError(error.OperationBudgetExceeded, s.entry(a, &rows, &open, 31));
    const choices = [_][]const Choice{ &.{.{ .setting = 0 }}, &.{.{ .setting = 0 }} };
    var path = (try s.prove(a, 0, rows[0], &open, &choices)).?;
    defer path.deinit();
    try path.check(a, s, 0, rows[0], &open, &choices);
    try t.expectEqual(1, path.sign);
    try t.expectEqual(2, path.exponent);
    const config = @constCast(s.descriptors[0].settings);
    config[0] ^= 1;
    try t.expectError(error.InvalidDescriptor, s.verify(a, &rows));
    try t.expectError(error.InvalidDescriptor, path.check(a, s, 0, rows[0], &open, &choices));
}

test "island_ram splits an unaligned message over two words inside 286 padded bits" {
    const a = t.allocator;
    const crossing = tasks.Layout{ .tasks = 1, .q = 1, .bases = &.{}, .messages = &.{
        .{ .from = 0, .to = 0, .widths = &.{ 2, 2 }, .shift = 1, .padding = 143 },
    }, .positions = &.{
        .{ .task = 0, .recipe = 0, .fields = &.{.{ .port = .{ .send = .{ .message = 0, .lane = 0 } } }} },
        .{ .task = 0, .recipe = 0, .fields = &.{.{ .port = .{ .send = .{ .message = 0, .lane = 1 } } }} },
        .{ .task = 0, .recipe = 0, .fields = &.{.{ .port = .{ .receive = .{ .message = 0, .lane = 0 } } }} },
        .{ .task = 0, .recipe = 0, .fields = &.{.{ .port = .{ .receive = .{ .message = 0, .lane = 1 } } }} },
    } };
    var keys = [_]tree.Prepared{try (tree.Tree{ .nodes = &binary }).prepare(a, key_cap)};
    defer keys[0].deinit();
    var d = try tree.Dictionary.compile(a, &keys, dict_cap);
    defer d.deinit();
    var f = try tasks.Plan.issue(a, crossing, &keys, task_cap);
    defer f.deinit();
    const blocks = [_]Block{.{ .settings = &.{.{ .plan = f }} }};
    var p = try Program.compile(a, &blocks, d, .{ .bits = 16 });
    defer p.deinit();
    try t.expectEqual(6, p.image.stats.spans);
    try t.expectEqual(18, p.image.stats.message_words);
    const total = try p.contract(a, &.{}, 16 * p.image.steps);
    try t.expectEqual(16, total.assignments);
    try t.expectEqual(9, total.surviving);
    try t.expectEqual(9, total.value);
    var word: [286]u1 = @splat(0);
    word[0] = 1;
    word[143] = 1;
    word[144] = 1;
    const choices = [_]Choice{.{ .setting = 0, .shared = &word }};
    var x = try p.run(a, &.{}, &choices);
    defer x.deinit();
    try x.verify(a, p, p.layout(), &.{}, &choices);
    try t.expectEqual(1, x.sign());
    const indices = p.image.menus[0].alternatives[0].guesses;
    try t.expectEqual(1, x.guesses[indices[8]]);
    try t.expectEqual(32768, x.guesses[indices[9]]);
    for ([_]usize{ 1, 7, 17 }) |i| {
        x.guesses[indices[i]] = 1;
        try t.expect(try x.loaded.machine.execute(a, x.guesses) == null);
        try t.expectError(error.InvalidPadding, p.decode(a, p.layout(), x.guesses));
        x.guesses[indices[i]] = 0;
    }
    try x.verify(a, p, p.layout(), &.{}, &choices);
}

test "island_ram tagged settings preserve distinct same-sign witnesses" {
    const a = t.allocator;
    const layout = Layout{ .pins = 1, .shape = .{ .bits = 8, .code = 40, .data = 12, .capacity = 14, .steps = 28 } };
    var h = try layout.hardware(a, .{ .height = 8, .width = 8 }, .{ .wires = 4_000_000, .gates = 2_000_000, .incidences = 1_000_000 });
    defer h.deinit();
    var keys = [_]tree.Prepared{ try (tree.Tree{ .nodes = &leaf }).prepare(a, key_cap), try (tree.Tree{ .nodes = &binary }).prepare(a, key_cap) };
    defer for (&keys) |*k| k.deinit();
    var d = try tree.Dictionary.compile(a, &keys, dict_cap);
    defer d.deinit();
    var f = try tasks.Plan.issue(a, pair, &keys, task_cap);
    defer f.deinit();
    var g = try tasks.Plan.issue(a, loop, &keys, task_cap);
    defer g.deinit();
    const fixed = Setting{ .plan = f, .external = &.{1}, .fixed = &.{.{ .physical = 0, .value = 1 }} };
    var p = try Program.compile(a, &.{.{ .settings = &.{ fixed, .{ .plan = g } } }}, d, .{ .bits = 8 });
    defer p.deinit();
    try t.expect(std.meta.eql(layout, p.layout()));
    const fst = [_]Choice{.{ .setting = 1, .shared = &.{ 0, 0, 0 } }};
    const snd = [_]Choice{.{ .setting = 1, .shared = &.{ 1, 0, 0 } }};
    var x = (try h.prove(a, p, &.{1}, &fst)).?;
    defer x.deinit();
    var y = (try h.prove(a, p, &.{1}, &snd)).?;
    defer y.deinit();
    try t.expectEqual(-1, try x.check(a, h, p, &.{1}, &fst));
    try t.expectEqual(-1, try y.check(a, h, p, &.{1}, &snd));
    try t.expect(try h.prove(a, p, &.{0}, &snd) == null);
    std.mem.swap([]u1, &x.path, &y.path);
    try t.expectError(error.UnrelatedPath, x.check(a, h, p, &.{1}, &fst));
}
