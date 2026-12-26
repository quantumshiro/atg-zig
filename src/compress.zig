//! Exact generation of finite trivalent stages. Eliminate internal bits
//! by summing the affected tables. A replacement must be ternary after
//! extracting a common power of two. No cube-exclusion oracle is used.
const std = @import("std");
const pg = @import("program.zig");
const stage = @import("stage.zig");
const pipeline = @import("pipeline.zig");
const wide = @import("wide.zig");
const D = @import("algebra.zig").Dyadic;
const Tensor = @import("tensor.zig").Tensor;
const Gate = pg.Gate;
const A = std.mem.Allocator;
const math = std.math;
const missing = math.maxInt(usize);

pub const Work = struct {
    rounds: usize = 0,
    probes: u128 = 0,
    summands: u128 = 0,
    /// n = bits + gates + 1. At most n rounds, n candidates per round
    /// and 16 summands per candidate. Does not count dense verification.
    pub fn upper(p: pg.Program) !u128 {
        const n = @as(u128, p.bits) + p.gates.len + 1;
        return math.mul(u128, 16, try math.mul(u128, n, n));
    }
};
pub const Step = struct {
    program: pg.Program,
    exponent: i32,
    /// Number of the removed bit in the preceding program.
    removed: ?usize = null,
    pub fn evaluateWide(s: Step, a: A) !wide.Tensor {
        var out = try s.program.contractWide(a, false, math.maxInt(u128));
        errdefer out.deinit();
        try out.shiftInPlace(s.exponent);
        return out;
    }
    pub fn evaluate(s: Step, a: A) !Tensor(D) {
        var raw = try s.program.contract(a, false);
        defer raw.deinit();
        var out = try Tensor(D).init(a, raw.dims);
        errdefer out.deinit();
        for (raw.data, out.data) |v, *x| x.* = try D.init(v, s.exponent);
        return out;
    }
};

const Occurrence = struct {
    first: usize = missing,
    second: usize = missing,
    open: bool = false,
};
const Replacement = struct { gate: ?Gate = null, shift: i32 = 0 };
fn at(g: Gate, x: usize, b: usize, ids: []const usize, index: usize) i8 {
    var k: usize = 0;
    for (g.ids[0..g.arity]) |v| {
        const bit = if (v == x) b else blk: {
            const j = std.mem.indexOfScalar(usize, ids, v).?;
            break :blk (index >> @intCast(ids.len - 1 - j)) & 1;
        };
        k = 2 * k + bit;
    }
    return g.data[k];
}

fn candidate(p: pg.Program, x: usize, o: Occurrence, work: *Work) ?Replacement {
    work.probes += 1;
    if (o.first == missing) return .{ .shift = 1 };
    var ids: [3]usize = @splat(0);
    var len: usize = 0;
    for ([2]usize{ o.first, o.second }) |i| {
        if (i == missing) continue;
        const g = p.gates[i];
        for (g.ids[0..g.arity]) |v| {
            if (v == x or std.mem.indexOfScalar(usize, ids[0..len], v) != null) continue;
            if (len == 3) return null;
            ids[len] = v;
            len += 1;
        }
    }
    var gate = Gate{ .arity = @intCast(len), .ids = ids };
    var scale: u8 = 0;
    const size = @as(usize, 1) << gate.arity;
    for (0..size) |j| {
        var value: i8 = 0;
        for (0..2) |b| {
            work.summands += 1;
            const left = at(p.gates[o.first], x, b, ids[0..len], j);
            const right = if (o.second == missing) @as(i8, 1) else at(p.gates[o.second], x, b, ids[0..len], j);
            value += left * right;
        }
        if (value == 0) continue;
        if (scale != 0 and scale != @abs(value)) return null;
        scale = @abs(value);
        gate.data[j] = if (value > 0) 1 else -1;
    }
    const shift: i32 = @intFromBool(scale == 2);
    if (len == 0 and gate.data[0] == 1) return .{ .shift = shift };
    return .{ .gate = gate, .shift = shift };
}

fn renumber(i: usize, x: usize) usize {
    return i - @as(usize, @intFromBool(i > x));
}
fn advance(a: A, s: Step, buffer: []Occurrence, work: *Work, max_exponent: i32) !?Step {
    const p = s.program;
    const occ = buffer[0..p.bits];
    @memset(occ, .{});
    for (p.pins) |i| occ[i].open = true;
    for (p.gates, 0..) |g, i| for (g.ids[0..g.arity]) |v| {
        // Two incidences on the same gate are a trace, not a square.
        if (occ[v].first == missing) occ[v].first = i else if (occ[v].first != i) {
            occ[v].second = i;
        }
    };
    work.rounds += 1;
    for (occ, 0..) |o, x| {
        if (o.open) continue;
        const r = candidate(p, x, o, work) orelse continue;
        if (r.shift > max_exponent - s.exponent) continue;
        const removed = @as(usize, @intFromBool(o.first != missing)) + @as(usize, @intFromBool(o.second != missing));
        const gates = try a.alloc(Gate, p.gates.len - removed + @as(usize, @intFromBool(r.gate != null)));
        const pins = try a.alloc(usize, p.pins.len);
        for (p.pins, pins) |v, *dst| dst.* = renumber(v, x);
        var j: usize = 0;
        for (p.gates, 0..) |g, i| {
            if (i == o.first or i == o.second) continue;
            gates[j] = g;
            j += 1;
        }
        if (r.gate) |g| gates[j] = g;
        for (gates) |*g| for (g.ids[0..g.arity]) |*v| {
            v.* = renumber(v.*, x);
        };
        return .{ .program = .{ .bits = p.bits - 1, .pins = pins, .gates = gates }, .exponent = try math.add(i32, s.exponent, r.shift), .removed = x };
    }
    return null;
}

pub const Plan = struct {
    arena: std.heap.ArenaAllocator,
    steps: []const Step,
    work: Work,
    pub fn deinit(self: *Plan) void {
        self.arena.deinit();
        self.* = undefined;
    }
    pub fn last(self: Plan) Step {
        return self.steps[self.steps.len - 1];
    }
    pub fn residual(self: Plan) usize {
        const p = self.last().program;
        return p.bits - p.pins.len;
    }
    /// Snapshot the initial program as well. A one-step plan records
    /// that no legal local contraction was found, even on a scalar.
    pub fn init(a: A, p: pg.Program) !Plan {
        return initLimited(a, p, math.maxInt(i32));
    }

    /// Keep factors of two in hardware when the global descriptor cannot
    /// encode them. Other wires remain eligible for elimination.
    pub fn initLimited(a: A, p: pg.Program, max_exponent: i32) !Plan {
        if (max_exponent < 0) return error.InvalidParameter;
        try p.validate(a);
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        const tmp = arena.allocator();
        const buf = try a.alloc(Occurrence, p.bits);
        defer a.free(buf);
        var steps: std.ArrayList(Step) = .empty;
        var work = Work{};
        var current = Step{ .program = .{ .bits = p.bits, .pins = try tmp.dupe(usize, p.pins), .gates = try tmp.dupe(Gate, p.gates) }, .exponent = 0 };
        while (true) {
            try steps.append(tmp, current);
            current = try advance(tmp, current, buf, &work, max_exponent) orelse break;
        }
        return .{ .arena = arena, .steps = steps.items, .work = work };
    }
    /// Independent dense check, exponential in the number of exposed
    /// wires and potentially also the elimination width.
    pub fn verify(self: Plan, a: A) !void {
        if (self.steps.len == 0) return error.InvalidShape;
        var goal = try self.steps[0].evaluateWide(a);
        defer goal.deinit();
        for (self.steps[1..]) |s| {
            var v = try s.evaluateWide(a);
            defer v.deinit();
            if (!try goal.eql(v)) return error.ContractionMismatch;
        }
    }
    /// Use every snapshot as a whole stage. The path-count exponent
    /// bounds all internal assignments even before cancellation. The
    /// exponent window includes the global offset at every step.
    pub fn layersWide(self: Plan, a: A) !WideLayers {
        if (self.steps.len == 0) return error.InvalidShape;
        const n = self.steps[0].program.pins.len;
        if (n == 0) return error.NoOutputPins;
        const desc = try a.alloc(stage.WideDescriptor, self.steps.len);
        errdefer a.free(desc);
        const list = try a.alloc(pipeline.WideLayer, self.steps.len);
        errdefer a.free(list);
        for (self.steps, desc, list, 0..) |s, *d, *l, i| {
            if (s.program.pins.len != n or s.program.bits < n) return error.InvalidShape;
            const level = @as(u64, @abs(s.exponent)) + 1;
            const u = @max(level, s.program.bits - n);
            d.* = .{ .order = &.{0}, .settings = &.{}, .exponent = s.exponent };
            l.* = .{ .hardware = .{ .factors = 1, .pins_per_factor = n, .block = .{ .hardware = s.program } }, .descriptors = desc[i .. i + 1], .parameters = .{ .u = u, .level = level, .extra = 0, .b = 1, .delta = 1, .max_fee = 1 }, .limits = .{ .max_ops = math.maxInt(u128) } };
            _ = try l.parameters.rates();
        }
        return .{ .allocator = a, .items = list, .descriptors = desc };
    }
    /// Layers borrow the snapshots. The caller frees only the returned
    /// slice and descriptor data via Layers.deinit. No truncation occurs.
    pub fn layers(self: Plan, a: A) !Layers {
        if (self.steps.len == 0) return error.InvalidShape;
        const n = self.steps[0].program.pins.len;
        if (n == 0) return error.NoOutputPins;
        const desc = try a.alloc(stage.Descriptor, self.steps.len);
        errdefer a.free(desc);
        const list = try a.alloc(pipeline.Layer, self.steps.len);
        for (self.steps, 0..) |s, i| {
            desc[i] = .{ .order = &.{0}, .settings = &.{}, .exponent = s.exponent };
            list[i] = exactLayer(s.program, &.{}, desc[i .. i + 1]);
        }
        return .{ .allocator = a, .items = list, .descriptors = desc };
    }
};

fn exactLayer(p: pg.Program, settings: []const usize, ds: []const stage.Descriptor) pipeline.Layer {
    return .{ .hardware = .{ .factors = 1, .pins_per_factor = p.pins.len, .block = .{ .hardware = p, .settings = settings } }, .descriptors = ds, .limits = .{ .window = .{ .level = math.maxInt(i32), .bottom = math.minInt(i32), .low_rate = 0, .high_rate = 0 }, .low_cap = 0, .high_cap = 0, .path_bits = 128 } };
}
pub const Layers = LayerList(pipeline.Layer, stage.Descriptor);
pub const WideLayers = LayerList(pipeline.WideLayer, stage.WideDescriptor);
fn LayerList(comptime Layer: type, comptime Desc: type) type {
    return struct {
        allocator: A,
        items: []Layer,
        descriptors: []Desc,
        pub fn deinit(self: *@This()) void {
            self.allocator.free(self.items);
            self.allocator.free(self.descriptors);
            self.* = undefined;
        }
    };
}

test "automatic contraction, pin order and replay of every layer" {
    const a = std.testing.allocator;
    const p = pg.Program{ .bits = 5, .pins = &.{ 4, 0 }, .gates = &.{ .equal(0, 2), .equal(1, 2), .equal(1, 3), .equal(3, 4) } };
    var plan = try Plan.init(a, p);
    defer plan.deinit();
    try plan.verify(a);
    try std.testing.expectEqual(4, plan.steps.len);
    try std.testing.expectEqual(0, plan.residual());
    try std.testing.expectEqual(1, plan.last().program.gates.len);
    var ls = try plan.layers(a);
    defer ls.deinit();
    var id = try @import("rails.zig").identity(a, 1);
    defer id.deinit();
    var z = try id.add(a, id);
    defer z.deinit();
    var replay = try pipeline.run(a, 1, z, id, ls.items);
    defer replay.deinit();
    try std.testing.expectEqual(0, replay.recovery.denominator_bits);
}

test "traces, unused indices, signed sums and zero" {
    const a = std.testing.allocator;
    for ([_]pg.Program{
        .{ .bits = 3, .pins = &.{}, .gates = &.{ .equal(0, 0), .sign(1) } },
        .{ .bits = 3, .pins = &.{2}, .gates = &.{ .equal(0, 0), .pin(2, 0) } },
        .{ .bits = 4, .pins = &.{ 0, 3 }, .gates = &.{ .copy(0, 1, 2), .copy(1, 2, 3) } },
        .{ .bits = 0, .pins = &.{}, .gates = &.{} },
    }) |p| {
        var plan = try Plan.init(a, p);
        defer plan.deinit();
        try plan.verify(a);
        try std.testing.expectEqual(0, plan.residual());
    }
}

/// A streaming final stage for any residual trivalent program, even when
/// 2^r exceeds the machine index type. No coefficient or term is omitted.
/// Each term has only the output pins. The plan must outlive the stream.
/// Consume the borrowed Step before calling next again.
pub const Terminal = struct {
    allocator: A,
    source: Step,
    output_ids: []usize,
    pins: []usize,
    hidden: []usize,
    values: []u1,
    gates: []Gate,
    done: bool = false,

    pub fn init(a: A, plan: Plan) !Terminal {
        const s = plan.last();
        const p = s.program;
        const ids = try a.alloc(usize, p.bits);
        errdefer a.free(ids);
        @memset(ids, missing);
        const pins = try a.alloc(usize, p.pins.len);
        errdefer a.free(pins);
        for (p.pins, 0..) |x, i| {
            ids[x] = i;
            pins[i] = i;
        }
        const hidden = try a.alloc(usize, plan.residual());
        errdefer a.free(hidden);
        var j: usize = 0;
        for (ids, 0..) |k, i| if (k == missing) {
            hidden[j] = i;
            j += 1;
        };
        const values = try a.alloc(u1, p.bits);
        errdefer a.free(values);
        @memset(values, 0);
        return .{ .allocator = a, .source = s, .output_ids = ids, .pins = pins, .hidden = hidden, .values = values, .gates = try a.alloc(Gate, p.gates.len) };
    }
    pub fn deinit(self: *Terminal) void {
        self.allocator.free(self.output_ids);
        self.allocator.free(self.pins);
        self.allocator.free(self.hidden);
        self.allocator.free(self.values);
        self.allocator.free(self.gates);
        self.* = undefined;
    }
    pub fn next(self: *Terminal) ?Step {
        if (self.done) return null;
        for (self.source.program.gates, self.gates) |src, *g| {
            g.* = .{ .arity = 0 };
            for (src.ids[0..src.arity]) |id| if (self.output_ids[id] != missing) {
                g.ids[g.arity] = self.output_ids[id];
                g.arity += 1;
            };
            for (0..@as(usize, 1) << g.arity) |row| {
                var pos: usize = 0;
                var left: usize = g.arity;
                for (src.ids[0..src.arity]) |id| {
                    pos *= 2;
                    if (self.output_ids[id] == missing) pos += self.values[id] else {
                        left -= 1;
                        pos += (row >> @intCast(left)) & 1;
                    }
                }
                g.data[row] = src.data[pos];
            }
        }
        self.done = true;
        for (self.hidden) |i| {
            self.values[i] ^= 1;
            if (self.values[i] == 1) {
                self.done = false;
                break;
            }
        }
        return .{ .program = .{ .bits = self.pins.len, .pins = self.pins, .gates = self.gates }, .exponent = self.source.exponent };
    }
};

/// Evaluate the streaming sum under an explicit term limit. Reject the
/// entire request up front if the limit cannot cover every assignment.
pub fn finish(a: A, plan: Plan, max_terms: usize) !Tensor(D) {
    return finishWith(a, plan, max_terms, false);
}
pub fn finishWide(a: A, plan: Plan, max_terms: usize) !wide.Tensor {
    return finishWith(a, plan, max_terms, true);
}
fn finishWith(a: A, plan: Plan, max_terms: usize, comptime multi: bool) !(if (multi) wide.Tensor else Tensor(D)) {
    if (plan.steps.len == 0) return error.InvalidShape;
    const r = plan.residual();
    if (r >= @bitSizeOf(usize) or (@as(usize, 1) << @intCast(r)) > max_terms) return error.TermBudgetExceeded;
    var stream = try Terminal.init(a, plan);
    defer stream.deinit();
    const dims = try a.alloc(usize, stream.pins.len);
    defer a.free(dims);
    @memset(dims, 2);
    var out = try (if (multi) wide.Tensor else Tensor(D)).init(a, dims);
    errdefer out.deinit();
    while (stream.next()) |step| {
        var t = if (multi) try step.evaluateWide(a) else try step.evaluate(a);
        defer t.deinit();
        for (out.data, t.data) |*dst, x| {
            if (multi) try dst.append(a, x, false) else dst.* = try dst.add(x);
        }
    }
    return out;
}

test "two trivalent gates leave a four-index boundary, resolved by the stream" {
    const t = std.testing;
    const a = t.allocator;
    const p = pg.Program{ .bits = 5, .pins = &.{ 3, 1, 4, 0 }, .gates = &.{ .copy(0, 1, 2), .binary(2, 3, 4, .xor) } };
    var plan = try Plan.init(a, p);
    defer plan.deinit();
    try t.expectEqual(1, plan.residual());
    try t.expectError(error.TermBudgetExceeded, finish(a, plan, 1));
    var actual = try finish(a, plan, 2);
    defer actual.deinit();
    var goal = try plan.steps[0].evaluate(a);
    defer goal.deinit();
    try t.expect(goal.eql(actual));
}

test "exhaustive unary contraction of all ternary-valued binary tables" {
    const a = std.testing.allocator;
    for (0..81) |code| {
        var k = code;
        var entries: [4]i8 = undefined;
        for (&entries) |*v| {
            v.* = @as(i8, @intCast(k % 3)) - 1;
            k /= 3;
        }
        const g = try Gate.init(&.{ 1, 0 }, &entries);
        var plan = try Plan.init(a, .{ .gates = &.{g}, .bits = 2, .pins = &.{0} });
        defer plan.deinit();
        var result = try finish(a, plan, 2);
        defer result.deinit();
        for (result.data, 0..) |v, i| try std.testing.expectEqual(try D.init(entries[i] + entries[i + 2], 0), v);
    }
}

test "symbolic work counters and exact results for signed programs" {
    const a = std.testing.allocator;
    var prng = std.Random.DefaultPrng.init(11235);
    const rnd = prng.random();
    for (0..72) |i| {
        var vars = [_]usize{ 0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6 };
        rnd.shuffle(usize, &vars);
        var gates: [4]Gate = undefined;
        for (&gates, 0..) |*g, j| {
            var table: [8]i8 = undefined;
            for (&table) |*v| v.* = rnd.intRangeAtMost(i8, -1, 1);
            g.* = try Gate.init(vars[3 * j ..][0..3], &table);
        }
        const p = pg.Program{ .gates = &gates, .bits = 7 + i % 2, .pins = &.{ 1, 0 } };
        var plan = try Plan.init(a, p);
        defer plan.deinit();
        try plan.verify(a);
        try std.testing.expect(plan.steps.len <= p.bits + 1);
        try std.testing.expect(plan.work.summands <= try Work.upper(p));
        var actual = try finish(a, plan, 64);
        defer actual.deinit();
        var goal = try plan.steps[0].evaluate(a);
        defer goal.deinit();
        try std.testing.expect(goal.eql(actual));
    }
}
