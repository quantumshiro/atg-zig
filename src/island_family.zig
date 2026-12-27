//! Set global bounds before choosing any local setting or messages.
//! All graph blocks carry equally many original elementary factors.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const t = std.testing;
const tasks = @import("tasks.zig");
const ram = @import("island_ram.zig");
const packets = @import("task_packets.zig");
const islands = @import("islands.zig");
const charge = @import("island_measure.zig");
const pack = @import("island_pack.zig");
const D = tasks.tree.Dictionary;

pub const Menu = struct {
    local: []const ram.Setting,
    /// Number of public word operations used to construct the local plans.
    procedure: u128 = 0,
};
pub const Descriptor = struct {
    blocks: []const Menu,
    exponent: i64,
    negative: bool = false,
    /// Elementary factor labels in the old graph-block order.
    order: []const usize,
};
pub const Limits = struct {
    /// Each program is compiled and checked in its own scratch space.
    packets: packets.Budget,
    settings: usize,
    labels: usize,
    multiple: u128,
    c: u16,
    /// Maximum ratio of the largest cap to the average budget.
    ratio: u128,
    /// Multiplier on X* for the sum of the W_i.
    traffic: u128,
};
pub const Item = struct {
    words: u128 = 0,
    pins: usize = 0,
    shared: usize = 0,
    slack: u128 = 0,
};
pub const Row = struct {
    items: []Item,
    caps: []u128,
    ordered: []usize,
    grouping: islands.Assignment,
};
pub const Choice = struct {
    local: usize,
    open: []const u1,
    shared: []const u1,
};

fn configure(a: A, z: Menu, d: D, b: Limits, stop: islands.Stop) !Item {
    if (z.local.len == 0) return error.InvalidMenu;
    var x = Item{};
    for (z.local) |setting| {
        const p = setting.plan;
        const test_order = try setting.inverse(a);
        a.free(test_order);
        x.pins = @max(x.pins, p.report.open);
        var program = try packets.Program.compile(a, p, b.packets);
        defer program.deinit();
        const v = try charge.measure(a, program, d, .{
            .procedure = try math.add(u128, z.procedure, 1),
            .multiple = b.multiple,
            .c = b.c,
        });
        try v.check(stop.graph);
        x.words = @max(x.words, v.cap);
        x.shared = @max(x.shared, v.shared);
        x.slack = @max(x.slack, v.slack);
    }
    return x;
}

fn inspect(a: A, order: []const usize) !void {
    const seen = try a.alloc(bool, order.len);
    defer a.free(seen);
    @memset(seen, false);
    for (order) |i| {
        if (i >= order.len or seen[i]) return error.InvalidPermutation;
        seen[i] = true;
    }
}

pub const Family = struct {
    arena: std.heap.ArenaAllocator,
    source: []const Descriptor,
    dictionary: D,
    limits: Limits,
    stop: islands.Stop,
    pins_per_factor: usize,
    layout: islands.Layout,
    rows: []Row,

    pub fn deinit(f: *Family) void {
        f.arena.deinit();
        f.* = undefined;
    }
    /// Borrow the dictionary and all descriptors. The owned result
    /// contains caps and physical assignment tables only.
    pub fn prepare(a: A, source: []const Descriptor, d: D, scale: islands.Scale, b: Limits) !Family {
        const stop = try scale.choose();
        if (source.len == 0 or b.traffic == 0) return error.InvalidShape;
        if (scale.factors > b.labels / source.len or stop.blocks > b.settings / source.len) return error.DescriptionLimit;
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        const mem = arena.allocator();
        const rows = try mem.alloc(Row, source.len);
        const list = try mem.alloc([]const u128, source.len);
        var left = b.settings;
        const h = @as(u128, 1) << b.packets.log_h;
        const per = try math.mul(u128, try math.mul(u128, scale.slots, scale.copies), scale.pins);
        for (source, rows, list) |s, *r, *row| {
            if (s.order.len != scale.factors or s.blocks.len != stop.blocks) return error.InvalidShape;
            try inspect(a, s.order);
            if (@abs(s.exponent) > @as(u256, stop.size) * h) return error.Exponent;
            const items = try mem.alloc(Item, s.blocks.len);
            const caps = try mem.alloc(u128, s.blocks.len);
            var pins: u128 = 0;
            var shared: u128 = 0;
            for (s.blocks, items, caps) |z, *item, *cap| {
                if (z.local.len > left) return error.DescriptionLimit;
                left -= z.local.len;
                item.* = try configure(a, z, d, b, stop);
                for (z.local) |s0| if (try s0.pins() != per) return error.PinMismatch;
                cap.* = item.words;
                pins = try math.add(u128, pins, item.pins);
                shared = try math.add(u128, shared, item.shared);
            }
            if (pins > 2 * @as(u256, stop.e)) return error.PinLimit;
            if ((@as(u384, shared) << stop.final.shift) > @as(u384, b.traffic) * stop.final.numerator) return error.TrafficLimit;
            row.* = caps;
            r.items = items;
            r.caps = caps;
        }
        const layout = try islands.Layout.observe(list);
        try layout.bound(b.ratio);
        for (rows, source) |*r, s| {
            r.grouping = try layout.assign(mem, r.caps);
            r.ordered = try r.grouping.gather(usize, mem, s.order);
        }
        return .{ .arena = arena, .source = source, .dictionary = d, .limits = b, .stop = stop, .pins_per_factor = math.cast(usize, scale.pins) orelse return error.Overflow, .layout = layout, .rows = rows };
    }

    /// Interpret one physical cell in sequence. Choices remain indexed
    /// by the original graph blocks after the cap-dependent permutation.
    pub fn cell(f: Family, a: A, id: usize, index: usize, choices: []const Choice) !i8 {
        if (id >= f.rows.len or index >= f.layout.cells or choices.len != f.layout.blocks) return error.InvalidIndex;
        const row = f.rows[id];
        const n = f.layout.width;
        const portion = row.grouping.slots[index * n ..][0..n];
        var total: u128 = 0;
        var sign: i8 = 1;
        for (portion) |v| {
            if (v.block >= choices.len or v.start != total or v.cap != row.items[v.block].words) return error.InvalidOffset;
            total = try math.add(u128, total, v.cap);
            const z = f.source[id].blocks[v.block];
            const x = choices[v.block];
            if (x.local >= z.local.len) return error.InvalidSetting;
            const setting = z.local[x.local];
            const physical = try setting.physical(a, x.open);
            defer a.free(physical);
            const q = setting.plan;
            var p = try packets.Program.compile(a, q, f.limits.packets);
            defer p.deinit();
            var trace = try packets.issue(a, p, f.dictionary, physical, x.shared);
            defer trace.deinit();
            var m = try pack.Map.compile(a, q);
            defer m.deinit();
            var open = try pack.Words.init(a, physical);
            defer open.deinit(a);
            var shared = try pack.Words.init(a, x.shared);
            defer shared.deinit(a);
            var dst = try m.pack(a, open, shared);
            defer dst.deinit(a);
            sign *= try charge.replay(a, p, f.dictionary, physical, x.shared, dst, trace);
        }
        if (total != row.grouping.loads[index] or total > f.layout.limit) return error.InvalidCharge;
        return sign;
    }

    /// Signed contribution before the descriptor's power-of-two shift.
    pub fn weight(f: Family, a: A, id: usize, x: []const Choice) !i8 {
        if (id >= f.rows.len) return error.InvalidIndex;
        const r = f.rows[id];
        try r.grouping.verify(a, f.layout, r.caps);
        var s: i8 = if (f.source[id].negative) -1 else 1;
        for (0..f.layout.cells) |i| s *= try f.cell(a, id, i, x);
        return s;
    }
};

fn example(a: A, bad: bool) !void {
    const gate = @import("program.zig").Gate;
    var r = try tasks.replicas.compile(a, .{ .program = .{ .bits = 2, .pins = &.{1}, .gates = &.{ gate.equal(1, 0), gate.sign(0) } }, .copies = 8, .interval = 1, .shifts = &.{ 7, 0 } }, .{
        .plan = .{ .records = 8192, .open_bits = 128, .message_bits = 1024, .task_ports = 32, .task_work = 10000, .block_work = 50000, .key_bits = 512 },
        .lookup = .{ .key_bits = 512, .scratch_bits = 32, .operations = 2048 },
        .advice = .{ .rows = 4096, .vertices = 40960, .operations = 2000000 },
    });
    defer r.deinit();
    const p = ram.Setting{ .plan = r.plan };
    const u = Menu{ .local = &.{ p, p } };
    const v = Menu{ .local = &.{p}, .procedure = 3 };
    const source = [_]Descriptor{
        .{ .blocks = &.{ u, v }, .order = &.{ 0, 1 }, .exponent = -1, .negative = true },
        .{ .blocks = &.{ u, u }, .order = &.{ 1, 0 }, .exponent = 4 },
    };
    const scale = islands.Scale{ .factors = 2, .slots = 1, .pins = 8, .copies = 1, .budget = 1 << 28, .coefficient = 2, .first = 8 };
    const b = Limits{
        .packets = .{ .log_h = 18, .padded = 1024, .exchanged = 6144, .visits = 1536 },
        .settings = 7,
        .labels = 4,
        .ratio = 2,
        .multiple = 1,
        .c = 2,
        .traffic = 2,
    };
    var f = try Family.prepare(a, &source, r.dictionary, scale, b);
    defer f.deinit();
    try t.expectEqual(1, f.layout.cells);
    try t.expectEqualSlices(usize, &.{ 1, 0 }, f.rows[0].ordered);
    try t.expectEqualSlices(usize, &.{ 1, 0 }, f.rows[1].ordered);
    const data = [_]u1{ 1, 0, 0, 1, 0, 1, 0, 0 };
    const none = [_]u1{0} ** 8;
    var path = [_]Choice{ .{ .local = 1, .open = &data, .shared = &data }, .{ .local = 0, .open = &none, .shared = &none } };
    try t.expectEqual(1, try f.weight(a, 0, &path));
    if (bad) {
        var program = try emit(a, f, .{ .bits = 17 });
        defer program.deinit();
        try program.checkSize(1);
        try t.expectError(error.ProcessorTooLarge, program.checkSize(0));
        const both = data ++ none;
        const ns = [_]ram.Choice{ .{ .setting = 1, .shared = &data }, .{ .setting = 0, .shared = &none } };
        try t.expectEqual(1, try replay(a, f, program, 0, &both, &ns));
        try t.expectEqual(-1, try replay(a, f, program, 1, &(none ++ data), &ns));
        try t.expectEqual(0, try replay(a, f, program, 1, &both, &ns));
        try t.expectEqual(-1, try f.weight(a, 1, &path));
        path[0].shared = &none;
        try t.expectEqual(0, try f.weight(a, 0, &path));
        path[1].local = 1;
        try t.expectError(error.InvalidSetting, f.weight(a, 0, &path));
        var limits = b;
        limits.settings -= 1;
        try t.expectError(error.DescriptionLimit, Family.prepare(a, &source, r.dictionary, scale, limits));
        var hostile = source;
        hostile[1].order = &.{ 0, 0 };
        try t.expectError(error.InvalidPermutation, Family.prepare(a, &hostile, r.dictionary, scale, b));
    }
}
test "one common layout for all public descriptors and all local settings" {
    try example(t.allocator, true);
}

/// Owned RAM images. No reference to plans, recipes, or the dictionary
/// is required once the processor image has been emitted.
pub const Images = struct {
    arena: std.heap.ArenaAllocator,
    programs: []ram.Program,
    rows: []ram.Descriptor,
    layout: ram.Layout,
    pins_per_factor: usize,
    cap: u129,

    pub fn deinit(s: *Images) void {
        for (s.programs) |*p| p.deinit();
        s.arena.deinit();
        s.* = undefined;
    }
    /// A direct executable may use more words than the abstract
    /// packet procedure. Check the multiplier on the actual common
    /// code, advice and public clock, including all rounding.
    pub fn checkSize(s: Images, multiplier: u128) !void {
        const p = s.layout.shape;
        const n = @as(u256, p.code) + p.data + p.steps;
        if (n > @as(u257, multiplier) * s.cap) return error.ProcessorTooLarge;
    }
    pub fn stage(s: Images, a: A, tag: @import("routing.zig").Tag, cap: @import("tag_net.zig").Budget) !ram.Stage {
        return ram.Stage.compile(a, s.rows, s.pins_per_factor, tag, cap);
    }
};

pub fn emit(a: A, f: Family, b: ram.Limits) !Images {
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    const mem = arena.allocator();
    const n = try math.mul(usize, f.rows.len, f.layout.cells);
    const programs = try mem.alloc(ram.Program, n);
    var done: usize = 0;
    errdefer for (programs[0..done]) |*p| p.deinit();
    const out = try mem.alloc(ram.Descriptor, f.rows.len);
    const blocks = try a.alloc(ram.Block, f.layout.width);
    defer a.free(blocks);
    for (f.rows, f.source, out) |row, s, *z| {
        try row.grouping.verify(a, f.layout, row.caps);
        const labels = try row.grouping.gather(usize, mem, s.order);
        if (!std.mem.eql(usize, row.ordered, labels)) return error.InvalidPermutation;
        z.* = .{ .programs = programs[done..][0..f.layout.cells], .order = labels, .exponent = s.exponent, .negative = s.negative };
        for (0..f.layout.cells) |i| {
            const selected = row.grouping.slots[i * blocks.len ..][0..blocks.len];
            for (selected, blocks) |v, *x| x.* = .{ .settings = s.blocks[v.block].local };
            programs[done] = try ram.Program.compile(a, blocks, f.dictionary, b);
            done += 1;
        }
    }
    const common = try ram.Descriptor.common(out);
    if (common.pins != f.stop.e / f.layout.cells) return error.PinMismatch;
    return .{ .arena = arena, .programs = programs, .rows = out, .layout = common, .pins_per_factor = f.pins_per_factor, .cap = f.layout.limit };
}

/// Compare the signed path in the reordered common CPU with the
/// local packet verifier. The input is in original elementary order.
/// The choice vector follows the old graph blocks, before sorting.
pub fn replay(a: A, f: Family, s: Images, id: usize, open: []const u1, choices: []const ram.Choice) !i8 {
    if (id >= s.rows.len or id >= f.rows.len or choices.len != f.layout.blocks or open.len != f.stop.e or
        s.layout.pins != f.stop.e / f.layout.cells or s.pins_per_factor != f.pins_per_factor) return error.InvalidShape;
    const code = s.rows[id];
    const row = f.rows[id];
    const spec = f.source[id];
    if (code.programs.len != f.layout.cells or code.exponent != spec.exponent or code.negative != spec.negative or
        !std.mem.eql(usize, row.ordered, code.order)) return error.InvalidDescriptor;
    try row.grouping.verify(a, f.layout, row.caps);
    const pins = try a.alloc(u1, s.layout.pins);
    defer a.free(pins);
    const picked = try a.alloc(ram.Choice, f.layout.width);
    defer a.free(picked);
    const local = try a.alloc(Choice, choices.len);
    defer a.free(local);
    const stride = s.pins_per_factor;
    const span = pins.len / stride;
    const block = pins.len / f.layout.width;
    var answer: i8 = if (spec.negative) -1 else 1;
    for (code.programs, 0..) |p, i| {
        const slots = row.grouping.slots[i * f.layout.width ..][0..f.layout.width];
        for (code.order[i * span ..][0..span], 0..) |label, j| {
            if (label >= open.len / stride) return error.InvalidOrder;
            @memcpy(pins[j * stride ..][0..stride], open[label * stride ..][0..stride]);
        }
        for (slots, picked, 0..) |v, *x, j| {
            x.* = choices[v.block];
            local[v.block] = .{ .open = pins[block * j ..][0..block], .local = x.setting, .shared = x.shared };
        }
        const weight = try f.cell(a, id, i, local);
        var r = try p.runIn(a, s.layout, pins, picked);
        defer r.deinit();
        try r.verify(a, p, s.layout, pins, picked);
        if (r.sign() != weight) return error.PathMismatch;
        answer *= weight;
    }
    return answer;
}
