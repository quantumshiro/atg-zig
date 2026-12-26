//! Finite, replayable compression witnesses for §§9–15. Layer choices and
//! local error certificates are inputs. No asymptotic existence assumption
//! is needed to check a supplied witness.
const std = @import("std");
const A = std.mem.Allocator;
const wide = @import("wide.zig");
const stage = @import("stage.zig");
const routing = @import("routing.zig");
const sub = @import("substitution.zig");
const pg = @import("program.zig");
const layout = @import("layout.zig");
const rails = @import("rails.zig");
const lanes = @import("lanes.zig");
const potential = @import("potential.zig");
const descent = @import("descent.zig");
const energy = @import("energy.zig");
const Tensor = @import("tensor.zig").Tensor;
const D = @import("algebra.zig").Dyadic;

/// One cut per indicated internal bit in each compiled block. Both ends
/// are exposed in occurrence order. Their total must be the identity.
pub const Cut = struct { bit: usize, block: sub.Block };
pub const Layer = struct {
    hardware: stage.Stage,
    descriptors: []const stage.Descriptor,
    cuts: []const Cut = &.{},
    limits: sub.Limits,
    /// Physical evaluation order. It never changes the logical pin labels.
    placement: ?[]const usize = null,
};

/// An optional finite packing of block replicas. The graph has one base
/// per block family. Each marked tile is assigned to a logical block.
/// Same-direction chains contribute one unit of verification work per
/// participating tile. Distribute the work and keep each cell contiguous.
pub const Advice = struct {
    graph: energy.Layout,
    base_load: usize,
    parameters: lanes.Parameters,
    probes: potential.Parameters,
    scale: f64,
    distances: []const f64,
    joins: []const []const usize,
    tile_block: []const usize,
    cells: usize,
    pub fn order(s: Advice, a: A) ![]usize {
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const tmp = arena.allocator();
        var plan = try lanes.choose(tmp, s.graph, s.base_load, s.parameters);
        const n = try std.math.mul(usize, s.graph.lanes, s.graph.bases);
        if (s.tile_block.len != s.probes.tiles) return error.InvalidShape;
        for (s.tile_block) |v| if (v >= n) return error.InvalidIndex;
        const marks = try tmp.alloc(?usize, s.probes.tiles);
        _ = try s.probes.value(s.distances);
        try s.probes.marks(s.scale, s.distances, marks);
        const chain = try potential.chains(tmp, marks, s.joins, try s.probes.chainLength());
        const work = try tmp.alloc(usize, n);
        @memset(work, s.base_load);
        for (chain) |i| {
            const k = s.tile_block[i];
            work[k] = try std.math.add(usize, work[k], 1);
        }
        const fields = try plan.fields(tmp, s.graph);
        for (fields, 0..) |f, i| {
            const arc = s.graph.arcs[i / s.graph.lanes];
            for ([2]usize{ arc.from * s.graph.lanes + f.src_lane, arc.to * s.graph.lanes + f.dst_lane }) |j|
                work[j] = try std.math.add(usize, work[j], f.width);
        }
        const allocation = try descent.distribute(tmp, work, s.cells);
        const out = try a.alloc(usize, n);
        errdefer a.free(out);
        const group = try tmp.alloc(usize, n);
        for (out, 0..) |*v, i| {
            v.* = i;
            group[i] = try plan.group(i / s.graph.lanes, i % s.graph.lanes);
        }
        const Key = struct {
            cells: []const usize,
            groups: []const usize,
            fn less(k: @This(), i: usize, j: usize) bool {
                if (k.cells[i] != k.cells[j]) return k.cells[i] < k.cells[j];
                if (k.groups[i] != k.groups[j]) return k.groups[i] < k.groups[j];
                return i < j;
            }
        };
        std.mem.sort(usize, out, Key{ .cells = allocation.cell_for_block, .groups = group }, Key.less);
        return out;
    }
};

// Storage belongs to the replay arena.
fn compile(a: A, l: anytype, d: anytype, comptime multi: bool) !(if (multi) sub.wide.Term else sub.Term) {
    const s = l.hardware;
    const p = s.pins_per_factor;
    const width = s.block.hardware.pins.len;
    if (p == 0 or width == 0 or width % p != 0 or s.factors == 0 or !std.math.isPowerOfTwo(s.factors)) return error.InvalidShape;
    const slots = width / p;
    if (s.factors % slots != 0) return error.InvalidShape;
    const count = s.factors / slots;
    try layout.permutation(s.factors, d.order);
    if (l.placement) |order| try layout.permutation(count, order);
    const stride = s.block.settings.len;
    if (d.settings.len != try std.math.mul(usize, count, stride)) return error.InvalidShape;
    const routed = try a.alloc(usize, s.factors);
    for (routed, 0..) |*x, i| x.* = i;
    if (s.factors > 1) {
        const route = try routing.Route.init(a, d.order);
        try route.apply(usize, routed);
    }
    const n = try std.math.mul(usize, s.factors, p);
    const blocks = try a.alloc(if (multi) sub.wide.Block else sub.Block, try std.math.mul(usize, l.cuts.len, count));
    const pins = try a.alloc(usize, try std.math.add(usize, n, try std.math.mul(usize, 2, blocks.len)));
    var gates: std.ArrayList(pg.Gate) = .empty;
    if (d.negative) try gates.append(a, try pg.Gate.init(&.{}, &.{-1}));
    var bits: usize = 0;
    for (0..count) |seq| {
        const b = if (l.placement) |o| o[seq] else seq;
        const block = (try s.block.compile(a, d.settings[b * stride ..][0..stride])).program;
        const start = gates.items.len;
        for (block.pins, 0..) |pin, i| pins[routed[b * slots + i / p] * p + i % p] = try std.math.add(usize, bits, pin);
        const base = bits;
        bits = try std.math.add(usize, bits, block.bits);
        for (block.gates) |g| {
            var copy = g;
            for (copy.ids[0..copy.arity]) |*id| id.* += base;
            try gates.append(a, copy);
        }
        for (l.cuts, 0..) |cut, j| {
            if (cut.bit >= block.bits or layout.contains(block.pins, cut.bit)) return error.InvalidCut;
            if (multi) {
                const rows = cut.block.rows;
                if (rows.len != 4) return error.InvalidShape;
                // The substitution checker independently verifies every sum.
                for (rows, 0..) |row, i| if (row.one != (i % 3 == 0)) return error.InvalidDemand;
            } else {
                const t = cut.block.entries;
                if (!std.mem.eql(usize, t.dims, &.{ 2, 2 }) or t.data.len != 4) return error.InvalidShape;
                for (t.data, 0..) |v, i| if (!(try v.total()).eql(if (i % 3 == 0) D.one else D.zero)) return error.InvalidDemand;
            }
            var seen: usize = 0;
            for (gates.items[start..]) |*g| for (g.ids[0..g.arity]) |*id| {
                if (id.* == base + cut.bit) {
                    seen += 1;
                    if (seen == 2) id.* = bits;
                }
            };
            if (seen != 2) return error.InvalidCut;
            const k = b * l.cuts.len + j;
            pins[n + 2 * k] = base + cut.bit;
            pins[n + 2 * k + 1] = bits;
            bits = try std.math.add(usize, bits, 1);
            blocks[k] = cut.block;
        }
    }
    return .{ .exterior = .{ .bits = bits, .pins = pins, .gates = gates.items }, .exponent = d.exponent, .blocks = blocks };
}

pub const Report = struct {
    recovery: rails.Recovery,
    max_paths: u128,
    pub fn deinit(r: *Report) void {
        r.recovery.deinit();
        r.* = undefined;
    }
};

/// Replay a sequence of stages. Require the *entire* next stage to equal
/// the retained output of its predecessor. At the end verify Z = I + F,
/// both error budgets and the exact reconstruction at every coordinate.
pub fn run(a: A, e: usize, z: Tensor(D), c: Tensor(D), layers: []const Layer) !Report {
    if (e == 0 or e >= @bitSizeOf(usize) / 2 or layers.len == 0) return error.InvalidShape;
    var short: ?Tensor(D) = null;
    defer if (short) |*t| t.deinit();
    var original: ?Tensor(D) = null;
    defer if (original) |*t| t.deinit();
    var peak: u128 = 0;
    for (layers) |l| {
        if (try std.math.mul(usize, l.hardware.factors, l.hardware.pins_per_factor) != 2 * e) return error.InvalidShape;
        var exact = try l.hardware.evaluate(a, l.descriptors);
        defer exact.deinit();
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const tmp = arena.allocator();
        const terms = try tmp.alloc(sub.Term, l.descriptors.len);
        for (terms, l.descriptors) |*t, d| t.* = try compile(tmp, l, d, false);
        var result = try sub.evaluate(a, 2 * e, terms, l.limits);
        defer result.deinit();
        peak = @max(peak, result.max_paths);
        for (exact.data, result.entries.data) |v, triple| if (!v.eql(try triple.total())) return error.SubstitutionMismatch;
        if (short) |prior| {
            if (!prior.eql(exact)) return error.LayerMismatch;
        } else {
            original = try exact.clone(a);
            short = try Tensor(D).init(a, exact.dims);
        }
        for (short.?.data, result.entries.data) |*v, x| v.* = x.z;
    }
    if (!z.sameShape(short.?)) return error.InvalidShape;
    var id = try rails.identity(a, e);
    defer id.deinit();
    var recovered = try rails.recover(a, e, z, original.?, short.?, c);
    errdefer recovered.deinit();
    for (recovered.components.data, id.data) |v, x| if (!(try v.total()).eql(x)) return error.RecoveryMismatch;
    return .{ .recovery = recovered, .max_paths = peak };
}

test "replay two routed stages with a real wire cut and both exponent tails" {
    const t = std.testing;
    const a = t.allocator;
    const Triple = @import("modular.zig").Triple;
    var wire = try Tensor(Triple).fromSlice(a, &.{ 2, 2 }, &.{ .{ .z = .one }, .zero, .zero, .{ .z = .one } });
    defer wire.deinit();
    const cuts = [_]Cut{.{ .bit = 2, .block = .{ .weight = 1, .entries = wire } }};
    const s = stage.Stage{ .factors = 4, .pins_per_factor = 1, .block = .{ .hardware = .{ .bits = 3, .pins = &.{0}, .gates = &.{ .equal(0, 2), .equal(2, 1), .pin(1, 0) } } } };
    const ds = [_]stage.Descriptor{ .{ .exponent = 0, .order = &.{ 1, 0, 3, 2 }, .settings = &.{} }, .{ .exponent = 40, .order = &.{ 1, 0, 3, 2 }, .settings = &.{} }, .{ .exponent = -42, .order = &.{ 0, 1, 2, 3 }, .settings = &.{} } };
    const limits = sub.Limits{ .window = .{ .level = 40, .bottom = -40, .low_rate = 1, .high_rate = 1 }, .low_cap = 0, .high_cap = 0, .path_bits = 8 };
    const p = try potential.Parameters.init(1, 1, 1, 2, 2);
    const advice = Advice{ .graph = .{ .bases = 2, .lanes = 2, .arcs = &.{ .{ .from = 0, .to = 1, .shift = 1, .widths = &.{ 1, 1 } }, .{ .from = 1, .to = 0, .shift = 0, .widths = &.{ 1, 1 } } } }, .base_load = 1, .parameters = .{ .reference = 16, .d = 1, .r = 2, .high = 2 }, .probes = p, .scale = 1, .distances = &(@as([39]f64, @splat(0))), .joins = &(@as([19][]const usize, @splat(&.{}))), .tile_block = &(@as([19]usize, @splat(0))), .cells = 2 };
    const order = try advice.order(a);
    defer a.free(order);
    var first = Layer{ .hardware = s, .descriptors = &ds, .limits = limits, .cuts = &cuts, .placement = order };
    var second = first;
    second.descriptors = ds[0..1];
    second.cuts = &.{};
    var z = try s.evaluate(a, ds[0..1]);
    defer z.deinit();
    var id = try rails.identity(a, 2);
    defer id.deinit();
    const delta = try D.pow2(40).add(D.pow2(-42));
    for (z.data, id.data) |*x, y| x.* = try x.add(y);

    var c = try id.clone(a);
    c.data[0] = try D.one.sub(delta);
    defer c.deinit();
    var result = try run(a, 2, z, c, &.{ first, second });
    defer result.deinit();
    try t.expectEqual(42, result.recovery.denominator_bits);
    try t.expectEqual(D.pow2(40), result.recovery.components.data[0].high);
    try t.expectEqual(D.pow2(-42), result.recovery.components.data[0].low);
    second.descriptors = ds[1..2];
    try t.expectError(error.LayerMismatch, run(a, 2, z, c, &.{ first, second }));
    first.limits.path_bits = 0;
    try t.expectError(error.PathBudgetExceeded, run(a, 2, z, c, &.{first}));
}

const ram = @import("ram.zig");
const histogram = @import("histogram.zig");

/// One proposed signed selector. The histogram gives a common prefix
/// and the widths of the messages. Payloads become local settings, in
/// supply edge order, with no padding. The RAM input is the permutation,
/// then the ordered fine type ids, then the payload bits, one word each.
/// A descriptor borrows order and the caller's settings buffer.
pub const Control = struct {
    types: histogram.Histogram,
    messages: []const rails.Message,
    order: []const usize,
    sender: []const u1,
    receiver: []const u1,
    quantum: usize,
    per_factor: usize,
    code: []const ram.Instruction,
    capacity: usize,
    bits: u8,
    guesses: []const u128,
    pub fn descriptor(self: Control, a: A, settings: []u1) !stage.Descriptor {
        const d = try self.descriptorWide(a, settings);
        return .{ .order = d.order, .settings = d.settings, .exponent = std.math.cast(i32, d.exponent) orelse return error.Overflow, .negative = d.negative };
    }
    pub fn descriptorWide(self: Control, a: A, settings: []u1) !stage.WideDescriptor {
        if (self.messages.len != self.types.widths.len or self.order.len == 0) return error.InvalidShape;
        try layout.permutation(self.order.len, self.order);
        var packing = try rails.Packing.init(a, self.order.len, self.quantum, self.messages, self.sender.len, self.per_factor);
        defer packing.deinit();
        if (!packing.accepts(self.sender, self.receiver)) return error.InvalidMessage;
        const words = try a.alloc([]const u1, self.messages.len);
        defer a.free(words);
        var length: usize = 0;
        for (self.messages, self.types.widths, packing.offsets, words) |m, width, offset, *word| {
            if (m.bits != width) return error.InvalidShape;
            word.* = self.receiver[offset..][0..width];
            length = try std.math.add(usize, length, width - self.types.selector);
        }
        if (length != settings.len) return error.InvalidShape;
        const sequence = try self.types.verify(a, words);
        defer a.free(sequence);
        const size = try std.math.add(usize, try std.math.add(usize, self.order.len, sequence.len), length);
        const input = try a.alloc(u128, size);
        defer a.free(input);
        for (self.order, 0..) |v, i| input[i] = v;
        for (sequence, 0..) |v, i| input[self.order.len + i] = v;
        const payload = input[self.order.len + sequence.len ..];
        var pos: usize = 0;
        for (words) |word| for (word[self.types.selector..]) |bit| {
            payload[pos] = bit;
            pos += 1;
        };
        const machine = ram.Machine{ .input = input, .bits = self.bits, .capacity = self.capacity, .steps = self.guesses.len, .code = self.code };
        var trace = try machine.execute(a, self.guesses) orelse return error.Rejected;
        defer trace.deinit();
        if (!try machine.verify(a, self.guesses, trace)) return error.InvalidTrace;
        const exponent = std.math.cast(i64, self.types.exponent) orelse return error.Overflow;
        for (payload, settings) |v, *b| b.* = @intCast(v);
        return .{ .order = self.order, .settings = settings, .exponent = exponent, .negative = trace.sign < 0 };
    }
};

test "selector packet drives a signed RAM, tagged swap and rail recovery" {
    const t = std.testing;
    const a = t.allocator;
    const cat = histogram.Catalog{ .m = 1, .selector_bits = 2, .correction_bits = 0, .kinds = &.{.{ .class = .ordinary, .exponent = 0, .widths = &.{ 1, 1 } }} };
    var h = try histogram.Histogram.init(a, cat, &.{1});
    defer h.deinit();
    // Each message has a two-bit shared selector, an address and a padding zero.
    const packet = [_]u1{ 0, 0, 1, 0, 0, 0, 0, 0 };
    var ctrl = Control{ .types = h, .messages = &.{ .{ .from = 0, .to = 1, .bits = 3 }, .{ .from = 1, .to = 0, .bits = 3 } }, .order = &.{ 0, 1 }, .sender = &packet, .receiver = &packet, .quantum = 4, .per_factor = 8, .bits = 6, .capacity = 5, .guesses = &.{ 0, 0, 0 }, .code = &.{ .{ .op = .load, .arg = 3 }, .{ .op = .sign }, .{ .op = .accept } } };
    var settings: [2]u1 = undefined;
    const d = try ctrl.descriptor(a, &settings);
    try t.expect(d.negative);
    try t.expectEqualSlices(u1, &.{ 1, 0 }, d.settings);
    const s = stage.Stage{ .factors = 2, .pins_per_factor = 2, .block = .{ .hardware = .{ .bits = 6, .pins = &.{ 0, 1, 2, 3 }, .gates = &.{} }, .settings = &.{ 4, 5 }, .calls = &.{.{ .tag = .{ .height = 1, .width = 1 }, .input = &.{ 0, 1 }, .output = &.{ 2, 3 }, .addresses = &.{ 4, 5 } }} } };
    const l = Layer{ .hardware = s, .descriptors = &.{d}, .limits = .{ .window = .{ .level = 40, .bottom = -40, .low_rate = 1, .high_rate = 1 }, .low_cap = 0, .high_cap = 0, .path_bits = 0 } };
    var id = try rails.identity(a, 2);
    defer id.deinit();
    var z = try id.clone(a);
    defer z.deinit();
    for (0..4) |x| {
        const y = x / 2 + 2 * (x % 2);
        z.data[4 * x + y] = try z.data[4 * x + y].sub(D.one);
    }
    var schedule = Schedule{ .first = 2, .cutoff = 2, .w = 1, .b0 = 0, .d = 0.04, .kappa = 0.09, .initial_log_budget = 1 };
    var result = try schedule.replay(a, 2, z, id, &.{ l, l });
    defer result.deinit();
    try t.expectEqual(1, result.max_paths);
    schedule.initial_log_budget = 0;
    try t.expectError(error.VolumeExceeded, schedule.replay(a, 2, z, id, &.{ l, l }));
    try t.expectError(error.InvalidSchedule, schedule.replay(a, 2, z, id, &.{l}));
    var bad = packet;
    bad[3] = 1;
    ctrl.sender = &bad;
    ctrl.receiver = &bad;
    try t.expectError(error.InvalidMessage, ctrl.descriptor(a, &settings));
    bad[3] = 0;
    bad[5] = 1;
    try t.expectError(error.SelectorMismatch, ctrl.descriptor(a, &settings));
    z.data[0] = D.one;
    try t.expectError(error.IdentityMismatch, run(a, 2, z, id, &.{l}));
}

/// Optional finite schedule for run. Supply one layer per height and one
/// final exact layer. Calls below a layer’s height may include
/// delayed work. The originating layer is not inferred. The budget is measured in bits
/// of data (one copy of each tag's payload), before fixing enable flags.
pub const Schedule = struct {
    first: usize,
    cutoff: usize,
    w: u8,
    b0: usize,
    d: f64,
    kappa: f64,
    initial_log_budget: f64,
    pub fn replay(s: Schedule, a: A, e: usize, z: Tensor(D), c: Tensor(D), layers: []const Layer) !Report {
        try s.validate(a, layers, false);
        return run(a, e, z, c, layers);
    }
    pub fn replayWide(s: Schedule, a: A, e: usize, z: wide.Tensor, c: wide.Tensor, layers: []const WideLayer, max_ops: u128) !WideReport {
        try s.validate(a, layers, true);
        return runWide(a, e, z, c, layers, max_ops);
    }
    fn validate(s: Schedule, a: A, layers: anytype, comptime multi: bool) !void {
        const levels = try descent.schedule(a, s.first, s.cutoff, s.w, s.b0, s.d, s.kappa, s.initial_log_budget);
        defer a.free(levels);
        if (layers.len != levels.len + 1) return error.InvalidSchedule;
        for (layers, 0..) |l, i| {
            const terminal = i == levels.len;
            const stage_height = if (terminal) s.cutoff - 1 else levels[i].height;
            var volume: usize = 0;
            for (l.hardware.block.calls) |call| {
                if (call.tag.height > stage_height) return error.HeightExceeded;
                volume = try std.math.add(usize, volume, try call.tag.volume());
            }
            const pins = l.hardware.block.hardware.pins.len;
            const total = try std.math.mul(usize, l.hardware.pins_per_factor, l.hardware.factors);
            if (pins == 0 or total % pins != 0) return error.InvalidShape;
            volume = try std.math.mul(usize, volume, total / pins);
            const log_budget = s.initial_log_budget + 13 * @as(f64, @floatFromInt(i));
            if (volume != 0 and @log2(@as(f64, @floatFromInt(volume))) > log_budget) return error.VolumeExceeded;
            if (terminal) {
                if (l.cuts.len != 0) return error.InexactTerminal;
                if (multi) {
                    const r = try l.parameters.rates();
                    for (l.descriptors) |d| if (d.exponent < r.bottom or d.exponent >= r.level) return error.InexactTerminal;
                } else {
                    for (l.descriptors) |d| if (l.limits.window.classify(d.exponent) != .keep) return error.InexactTerminal;
                }
            }
        }
    }
};

pub const WideCut = struct { bit: usize, block: sub.wide.Block };
pub const WideLayer = struct {
    hardware: stage.Stage,
    descriptors: []const stage.WideDescriptor,
    cuts: []const WideCut = &.{},
    parameters: sub.wide.Parameters,
    limits: sub.wide.Limits = .{},
    placement: ?[]const usize = null,
};

pub const WideReport = struct {
    recovery: rails.WideRecovery,
    max_paths: wide.Sum,
    operations: u128,
    peak_states: usize,
    pub fn deinit(r: *WideReport) void {
        r.max_paths.deinit(r.recovery.high.allocator);
        r.recovery.deinit();
        r.* = undefined;
    }
};

/// Check the independent stage evaluation against weighted substitution.
/// The retained part alone feeds the next stage. Charge both evaluations
/// against the same global limit and the current layer limit.
pub fn runWide(a: A, e: usize, z: wide.Tensor, c: wide.Tensor, layers: []const WideLayer, max_ops: u128) !WideReport {
    if (e == 0 or e >= @bitSizeOf(usize) / 2 or layers.len == 0) return error.InvalidShape;
    var short: ?wide.Tensor = null;
    defer if (short) |*t| t.deinit();
    var original: ?wide.Tensor = null;
    defer if (original) |*t| t.deinit();
    var peak = wide.Sum{};
    errdefer peak.deinit(a);
    var left = max_ops;
    var states: usize = 0;
    for (layers) |l| {
        if (try std.math.mul(usize, l.hardware.factors, l.hardware.pins_per_factor) != 2 * e) return error.InvalidShape;
        if (l.descriptors.len == 0) return error.EmptySet;
        const cap = @min(left, l.limits.max_ops);
        var balance = cap;
        var exact = try l.hardware.evaluateWideBudget(a, l.descriptors, &balance);
        defer exact.deinit();
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const tmp = arena.allocator();
        const terms = try tmp.alloc(sub.wide.Term, l.descriptors.len);
        for (terms, l.descriptors) |*t, d| t.* = try compile(tmp, l, d, true);
        var result = try sub.wide.evaluate(a, 2 * e, terms, l.parameters, .{ .max_ops = balance, .max_states = l.limits.max_states });
        defer result.deinit();
        left -= cap - balance + result.operations;
        states = @max(states, result.peak_states);
        for (exact.data, result.paths.data, 0..) |v, count, i| {
            var diff = try count.clone(a);
            defer diff.deinit(a);
            try diff.append(a, peak, true);
            if (diff.signum() > 0) {
                peak.deinit(a);
                peak = try count.clone(a);
            }
            var total = try result.total(a, i);
            defer total.deinit(a);
            if (!try v.eql(a, total)) return error.SubstitutionMismatch;
        }
        if (short) |*prior| {
            if (!try prior.eql(exact)) return error.LayerMismatch;
            prior.deinit();
            short = null;
        } else original = try exact.clone(a);
        short = try result.retained.clone(a);
    }
    return .{ .recovery = try rails.recoverWide(a, e, z, original.?, short.?, c), .max_paths = peak, .operations = max_ops - left, .peak_states = states };
}

fn wideExample(a: A, check_failures: bool) !void {
    const t = std.testing;
    const x = 1_000_000_000_000;
    const first = stage.Stage{ .factors = 1, .pins_per_factor = 2, .block = .{ .hardware = .{ .bits = 133, .pins = &.{ 0, 1 }, .gates = &.{ .equal(0, 2), .equal(2, 1) } } } };
    const last = stage.Stage{ .factors = 1, .pins_per_factor = 2, .block = .{ .hardware = .{ .bits = 2, .pins = &.{ 0, 1 }, .gates = &.{.equal(0, 1)} } } };
    const ds = [_]stage.WideDescriptor{
        .{ .exponent = -130, .order = &.{0}, .settings = &.{} },
        .{ .exponent = x, .order = &.{0}, .settings = &.{} },
        .{ .exponent = -x, .order = &.{0}, .settings = &.{} },
        .{ .exponent = 0, .order = &.{0}, .settings = &.{} },
    };
    var d = sub.wide.Row{ .one = true, .value = .{} };
    defer d.value.deinit(a);
    try d.value.z.add(a, .{ .m = 1, .exp = 0 }, false);
    const zero = sub.wide.Row{ .one = false, .value = .{} };
    var rows = [_]sub.wide.Row{ d, zero, zero, d };
    const cuts = [_]WideCut{.{ .bit = 2, .block = .{ .copies = 1, .fee = 1, .rows = &rows } }};
    const params = sub.wide.Parameters{ .u = 135, .b = 1, .delta = 1, .max_fee = 1, .level = 100, .extra = 0 };
    var layers = [_]WideLayer{
        .{ .hardware = first, .descriptors = ds[0..3], .cuts = &cuts, .parameters = params },
        .{ .hardware = last, .descriptors = ds[3..], .parameters = params },
    };
    const sched = Schedule{ .first = 2, .cutoff = 2, .w = 1, .b0 = 0, .d = 0.04, .kappa = 0.09, .initial_log_budget = 1 };
    var z = try rails.identityWide(a, 1);
    defer z.deinit();
    try z.shiftInPlace(1);
    var c = try rails.identityWide(a, 1);
    defer c.deinit();
    for ([_]usize{ 0, 3 }) |i| {
        try c.data[i].add(a, .{ .m = 1, .exp = x + 130 }, true);
        try c.data[i].add(a, .{ .m = 1, .exp = 130 - x }, true);
    }
    var out = try sched.replayWide(a, 1, z, c, &layers, 10_000_000);
    defer out.deinit();
    try t.expectEqual(131, out.max_paths.logFloor().?);
    try t.expectEqual(130, out.max_paths.valuation().?);
    try t.expectEqual(x - 130, out.recovery.denominator_bits);
    try t.expectEqual(x + 130, out.recovery.high.data[0].valuation().?);
    try t.expectEqual(130 - x, out.recovery.low.data[3].valuation().?);
    if (!check_failures) return;
    try t.expectError(error.OperationBudgetExceeded, runWide(a, 1, z, c, &layers, out.operations - 1));
    layers[1].descriptors = ds[0..1];
    try t.expectError(error.LayerMismatch, runWide(a, 1, z, c, &layers, out.operations));
    layers[1].descriptors = ds[2..3];
    try t.expectError(error.InexactTerminal, sched.replayWide(a, 1, z, c, &layers, out.operations));
    rows[1].one = true;
    try t.expectError(error.InvalidDemand, runWide(a, 1, z, c, &layers, out.operations));
}

test "wide schedule with a genuine cut, 130 free bits, two tails and a smaller terminal stage" {
    try wideExample(std.testing.allocator, true);
}
