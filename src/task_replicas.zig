//! Produce the local leaves, intact pin groups and XOR message ports
//! for every replica of a binary program. Free ends are implicit ones.
const std = @import("std");
const math = std.math;
const t = std.testing;
const A = std.mem.Allocator;
const tasks = @import("tasks.zig");
const tree = tasks.tree;
const wide = @import("wide.zig");
const program = @import("program.zig");
const Gate = program.Gate;

pub const Request = struct {
    program: program.Program,
    copies: usize,
    interval: usize,
    shifts: []const usize,
    /// Gate-major, then replica-major. Unused table slots are ignored.
    varying: ?[]const [8]i8 = null,
};

pub const Budget = struct {
    plan: tasks.Limits,
    lookup: tree.Limits,
    advice: tree.Advice,
};

const End = struct { gate: usize, leg: usize };
const Wire = struct {
    pin: ?usize = null,
    ends: [2]End = undefined,
    used: usize = 0,
};
const Incidence = union(enum) {
    open: struct { base: usize, leg: usize },
    send: usize,
    receive: struct { message: usize, shift: usize },
};

pub const Compiled = struct {
    arena: std.heap.ArenaAllocator,
    recipes: []tree.Prepared,
    dictionary: tree.Dictionary,
    plan: tasks.Plan,
    layout: tasks.Layout,
    /// Position of each original pin bit in the grouped input.
    external: []const usize,

    pub fn deinit(c: *Compiled) void {
        c.plan.deinit();
        c.dictionary.deinit();
        for (c.recipes) |*p| p.deinit();
        c.arena.deinit();
        c.* = undefined;
    }
    pub fn assign(c: Compiled, pins: []const u1, out: []u1) !void {
        if (pins.len != c.external.len or out.len != pins.len) return error.InvalidShape;
        for (pins, c.external) |b, i| out[i] = b;
    }
    pub fn contract(c: Compiled, a: A, pins: []const u1, max_work: u128) !tasks.Result {
        const open = try a.alloc(u1, c.external.len);
        defer a.free(open);
        try c.assign(pins, open);
        return c.plan.contract(a, c.dictionary, open, max_work);
    }

    /// Return the original pin order with replicas consecutive per pin.
    pub fn contractWide(c: Compiled, a: A, unsigned: bool, max_work: u128) !wide.Tensor {
        var raw = try c.plan.contractWide(a, c.dictionary, unsigned, max_work);
        defer raw.deinit();
        var out = try wide.Tensor.init(a, raw.dims);
        errdefer out.deinit();
        const n = c.external.len;
        for (out.data, 0..) |*v, x| {
            var y: usize = 0;
            for (c.external, 0..) |to, from| {
                const bit = (x >> @intCast(n - 1 - from)) & 1;
                y |= bit << @intCast(n - 1 - to);
            }
            std.mem.swap(wide.Sum, v, &raw.data[y]);
        }
        return out;
    }
};

fn addGate(arena: A, gates: *std.ArrayList(Gate), wires: []Wire, g: Gate, cap: usize) !void {
    if (gates.items.len >= cap) return error.RecordLimit;
    for (g.ids[0..g.arity], 0..) |id, leg| {
        const w = &wires[id];
        if (w.used >= 2) return error.TooManyIncidences;
        w.ends[w.used] = .{ .gate = gates.items.len, .leg = leg };
        w.used += 1;
    }
    try gates.append(arena, g);
}

/// Build all headers and the common dictionary before the pins are
/// known. The result owns its data, including all varying truth tables.
pub fn compile(a: A, r: Request, b: Budget) !Compiled {
    const p = r.program;
    const h = r.copies;
    const q = r.interval;
    const cap = b.plan.records;
    if (h == 0 or q == 0 or !math.isPowerOfTwo(h) or !math.isPowerOfTwo(q) or q > h) return error.InvalidInterval;
    if (p.bits > cap or p.gates.len > cap or p.pins.len > p.bits) return error.RecordLimit;
    if (r.shifts.len != p.bits) return error.InvalidShape;
    const u = h / q;
    if (u > cap) return error.RecordLimit;
    if (r.varying) |rows| if (rows.len != try math.mul(usize, p.gates.len, h)) return error.InvalidShape;
    const open = try math.mul(usize, p.pins.len, h);
    if (open > b.plan.open_bits) return error.OpenLimit;
    if (try math.mul(usize, p.bits - p.pins.len, h) > b.plan.message_bits) return error.TrafficLimit;
    try p.validate(a);

    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    const mem = arena.allocator();
    const wires = try mem.alloc(Wire, p.bits);
    @memset(wires, .{});
    for (p.pins, 0..) |id, i| wires[id].pin = i;
    var gates: std.ArrayList(Gate) = .empty;
    for (p.gates) |g| try addGate(mem, &gates, wires, g, cap);
    for (wires, r.shifts, 0..) |*w, s, id| {
        if (s >= h or (s != 0 and (w.used != 2 or w.pin != null))) return error.InvalidShift;
        const need: usize = if (w.pin == null) 2 else 1;
        while (w.used < need) try addGate(mem, &gates, wires, try Gate.init(&.{id}, &.{ 1, 1 }), cap);
    }
    if (gates.items.len == 0) try addGate(mem, &gates, wires, try Gate.init(&.{}, &.{1}), cap);
    const count = try math.mul(usize, u, gates.items.len);
    if (count > cap) return error.RecordLimit;
    const ports = try mem.alloc([3]Incidence, gates.items.len);
    const widths = try mem.alloc(usize, u);
    @memset(widths, q);
    const messages = try mem.alloc(tasks.Message, p.bits - p.pins.len);
    var cursor: usize = 0;
    for (wires, r.shifts) |w, s| {
        if (w.pin != null) continue;
        const x = w.ends[0];
        const y = w.ends[1];
        messages[cursor] = .{ .from = x.gate, .to = y.gate, .shift = s / q, .widths = widths };
        ports[x.gate][x.leg] = .{ .send = cursor };
        ports[y.gate][y.leg] = .{ .receive = .{ .message = cursor, .shift = s % q } };
        cursor += 1;
    }
    const offsets = try mem.alloc(usize, open);
    var bases: std.ArrayList(tasks.Open) = .empty;
    var first: usize = 0;
    for (gates.items, 0..) |g, i| {
        var legs: usize = 0;
        for (g.ids[0..g.arity], 0..) |id, j| {
            if (wires[id].pin) |pin| {
                ports[i][j] = .{ .open = .{ .base = bases.items.len, .leg = legs } };
                for (0..h) |r0| offsets[pin * h + r0] = first + r0;
                legs += 1;
                first += h;
            }
        }
        if (legs != 0) {
            const owners = try mem.alloc(usize, u);
            @memset(owners, i);
            try bases.append(mem, .{ .legs = legs, .owners = owners });
        }
    }
    const positions = try mem.alloc(tasks.Position, count);
    const recipes = try mem.alloc(tree.Prepared, if (r.varying == null) gates.items.len else count);
    var done: usize = 0;
    errdefer for (recipes[0..done]) |*recipe| recipe.deinit();
    const nodes = try mem.alloc(tree.Node, recipes.len);
    var budget = b.lookup;
    budget.key_bits = @min(b.lookup.key_bits, b.plan.key_bits);
    for (gates.items, 0..) |g, i| {
        const row = @as(usize, 1) << g.arity;
        const uniform = r.varying == null or i >= p.gates.len;
        const rows = if (uniform) @as(usize, 1) else q;
        if (try math.mul(usize, row, rows) > budget.key_bits) return error.KeyTooLong;
        for (0..u) |group| {
            const fields = try mem.alloc(tasks.Binding, g.arity);
            var shifts: [4]usize = @splat(0);
            for (fields, 0..) |*f, j| {
                f.* = switch (ports[i][j]) {
                    .open => |o| .{ .port = .{ .open = .{ .base = o.base, .leg = o.leg, .group = group } } },
                    .send => |id| .{ .port = .{ .send = .{ .message = id, .lane = group } } },
                    .receive => |v| recv: {
                        shifts[j] = v.shift;
                        break :recv .{ .port = .{ .receive = .{ .message = v.message, .lane = group } } };
                    },
                };
            }
            const ri = if (r.varying == null) i else i * u + group;
            positions[i * u + group] = .{ .task = i, .recipe = ri, .fields = fields };
            if (ri < done) continue;
            const data = try mem.alloc(i8, row * rows);
            for (0..rows) |k| {
                const src = if (uniform) g.data else r.varying.?[i * h + group * q + k];
                @memcpy(data[k * row ..][0..row], src[0..row]);
            }
            nodes[ri] = try tree.Tree.fromLeaf(.{ .legs = g.arity, .copies = q, .shifts = shifts, .uniform = uniform, .data = data });
            recipes[ri] = try (tree.Tree{ .nodes = nodes[ri..][0..1] }).prepare(a, budget);
            done += 1;
        }
    }
    const layout = tasks.Layout{ .tasks = gates.items.len, .q = q, .bases = bases.items, .messages = messages, .positions = positions };
    var plan = try tasks.Plan.issue(a, layout, recipes, b.plan);
    errdefer plan.deinit();
    const dictionary = try tree.Dictionary.compile(a, recipes, b.advice);
    return .{ .arena = arena, .recipes = recipes, .dictionary = dictionary, .plan = plan, .layout = layout, .external = offsets };
}

const test_budget = Budget{
    .plan = .{ .records = 1024, .open_bits = 1024, .message_bits = 1024, .task_ports = 8, .task_work = 4096, .block_work = 20000, .key_bits = 256 },
    .lookup = .{ .key_bits = 256, .scratch_bits = 128, .operations = 256 },
    .advice = .{ .rows = 512, .vertices = 4096, .operations = 50000 },
};

fn compare(a: A, r: Request, c: Compiled, unsigned: bool) !void {
    var y = try c.contractWide(a, unsigned, 2_000_000);
    defer y.deinit();
    var replica = try r.program.replicate(a, r.copies, r.shifts);
    defer replica.deinit();
    if (r.varying) |rows| {
        for (@constCast(replica.program.gates), rows) |*g, row| g.data = row;
    }
    var ref = try replica.program.contractWide(a, unsigned, 2_000_000);
    defer ref.deinit();
    try t.expect(try ref.eql(y));
}

test "replica compiler splits high and low XOR, restores pin order and keeps whole groups" {
    const a = t.allocator;
    const p = program.Program{ .bits = 3, .pins = &.{ 2, 0 }, .gates = &.{
        try Gate.init(&.{ 0, 1 }, &.{ -1, 0, 0, 1 }),
        try Gate.init(&.{ 1, 2 }, &.{ 1, 1, -1, 0 }),
    } };
    for (0..4) |shift| {
        const r = Request{ .program = p, .copies = 4, .interval = 2, .shifts = &.{ 0, shift, 0 } };
        var c = try compile(a, r, test_budget);
        defer c.deinit();
        try t.expectEqual(2, c.recipes.len);
        try t.expectEqual(4, c.layout.positions.len);
        try t.expectEqual(4, c.plan.report.traffic);
        try t.expectEqual(16, c.plan.report.reads);
        try t.expectEqual(shift / 2, c.layout.messages[0].shift);
        try t.expectEqual(shift % 2, c.recipes[1].tree.nodes[0].body.leaf.shifts[0]);
        try t.expectEqualSlices(usize, &.{ 4, 5, 6, 7, 0, 1, 2, 3 }, c.external);
        try compare(a, r, c, false);
        try compare(a, r, c, true);
    }
}

test "different tables for every replica, including negative outputs" {
    const a = t.allocator;
    const p = program.Program{ .bits = 2, .pins = &.{1}, .gates = &.{ Gate.equal(1, 0), Gate.sign(0) } };
    var rows: [8][8]i8 = undefined;
    for (0..4) |k| {
        rows[k] = p.gates[0].data;
        rows[4 + k] = (try Gate.init(&.{0}, if (k == 2) &.{ -1, -1 } else &.{ 1, -1 })).data;
    }
    const r = Request{ .program = p, .copies = 4, .interval = 2, .shifts = &.{ 3, 0 }, .varying = &rows };
    var c = try compile(a, r, test_budget);
    defer c.deinit();
    try t.expectEqual(4, c.recipes.len);
    try compare(a, r, c, false);
    rows[5][1] = 2;
    try t.expectError(error.InvalidDigit, compile(a, r, test_budget));
}

fn freeEnds(a: A) !void {
    const r = Request{ .program = .{ .bits = 3, .pins = &.{1}, .gates = &.{Gate.sign(2)} }, .copies = 1, .interval = 1, .shifts = &.{ 0, 0, 0 } };
    var c = try compile(a, r, test_budget);
    defer c.deinit();
    const out = try c.contract(a, &.{1}, 10000);
    try t.expectEqual(0, out.value);
    try t.expectEqual(4, out.surviving);
}
test "free ends, empty program, self-loops and allocation failures" {
    const a = t.allocator;
    try t.checkAllAllocationFailures(a, freeEnds, .{});
    const r = Request{ .program = .{ .bits = 1, .pins = &.{}, .gates = &.{Gate.equal(0, 0)} }, .copies = 4, .interval = 2, .shifts = &.{3} };
    var c = try compile(a, r, test_budget);
    defer c.deinit();
    try compare(a, r, c, false);
    try t.expectEqual(4, (try c.contract(a, &.{}, 100000)).surviving);
    var z = try compile(a, .{ .program = .{ .bits = 0, .pins = &.{}, .gates = &.{} }, .copies = 2, .interval = 2, .shifts = &.{} }, test_budget);
    defer z.deinit();
    try t.expectEqual(1, (try z.contract(a, &.{}, 500)).value);
}
