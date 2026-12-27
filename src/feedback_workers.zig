//! Execute a public trivalent setting on the original factors. Variable
//! tasks copy their assigned bit into every incident gate message. Each
//! gate is a local signed truth table. Tiled receipts supply the checked
//! side pins and pass all memory, processor and delivery verifications.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const pg = @import("program.zig");
const jobs = @import("feedback_jobs.zig");
const trace = @import("feedback_trace.zig");
const dictionary = @import("feedback_dictionary.zig");
const decoder = @import("feedback_decoder.zig");
const factor = @import("feedback_factor.zig");
const schema = @import("feedback_schema.zig");
const Check = factor.Check;
const Ref = factor.Ref;

const Port = struct {
    worker: usize,
    slot: Ref,
};

/// The same checking program can run through signed RAM or through its
/// local truth-table semantics for exhaustive witness enumeration.
pub const Kernel = union(enum) {
    ram: factor.Limits,
    tables,
    projected: decoder.Limits,
    /// Borrow this immutable image for the lifetime of the plan.
    dictionary: []const u1,

    fn validate(k: Kernel) !void {
        if (k == .dictionary) try dictionary.verify(k.dictionary);
    }

    fn run(k: Kernel, a: A, ops: []const Check, x: factor.Input) !i8 {
        return switch (k) {
            .ram => |b| factor.execute(a, ops, x, b),
            .dictionary => |code| dictionary.run(code, ops, x),
            .tables => factor.product(ops, x),
            .projected => |b| blk: {
                var p = try decoder.Program.compile(a, ops, b);
                defer p.deinit();
                break :blk p.run(x);
            },
        };
    }
};

pub const Limits = struct {
    trace: trace.Limits,
    jobs: jobs.Limits = .{},
    kernel: Kernel = .{ .ram = .{} },
};

const Worker = struct {
    checks: std.ArrayList(Check) = .empty,
    local: ?decoder.Program = null,
    fn deinit(w: *Worker, a: A) void {
        if (w.local) |*code| code.deinit();
        w.checks.deinit(a);
    }
    fn require(w: *Worker, a: A, p: Port, q: Port) !void {
        if (p.worker != q.worker) return error.RemoteInstruction;
        try w.checks.append(a, .equal(p.slot, q.slot));
    }
};

pub const Plan = struct {
    allocator: A,
    spec: schema.Schema,
    assignment: jobs.Plan,
    routing: jobs.Routing,
    workers: []Worker,
    limits: Limits,
    /// Sum of one RAM execution bound per factor.
    steps: u128,

    pub fn deinit(p: *Plan) void {
        p.spec.deinit();
        p.assignment.deinit();
        p.routing.deinit();
        for (p.workers) |*w| w.deinit(p.allocator);
        p.allocator.free(p.workers);
        p.* = undefined;
    }

    pub fn compile(a: A, h: jobs.Hardware, term: pg.Program, d: trace.Device, b: Limits) !Plan {
        try b.kernel.validate();
        var spec = try schema.Schema.init(a, h.layout, term, d, b.trace);
        errdefer spec.deinit();
        var allocation = try jobs.Plan.issue(a, h.layout, spec.public(), b.jobs);
        errdefer allocation.deinit();
        var routing = try h.assign(a, allocation);
        errdefer routing.deinit();
        const workers = try a.alloc(Worker, h.layout.channels.factors);
        @memset(workers, .{});
        errdefer {
            for (workers) |*w| w.deinit(a);
            a.free(workers);
        }
        var p = Plan{ .allocator = a, .spec = spec, .assignment = allocation, .routing = routing, .workers = workers, .limits = b, .steps = 0 };
        try p.install(a);
        return p;
    }

    fn message(p: Plan, id: usize, index: usize, send: bool) !Port {
        const m = p.assignment.messages;
        const link = m.links[id];
        const q = m.spec.quantum;
        const count = m.spec.per_factor / q;
        if (index >= link.message.bits) return error.InvalidIndex;
        const global = link.start + index + (if (send) 0 else m.spec.lambda);
        const slot = p.routing.tape.inverse[global / q];
        const worker = if (send) link.message.from else link.message.to;
        if (slot / count != worker) return error.InvalidAssignment;
        return .{ .worker = worker, .slot = .{ .shared = slot % count * q + global % q } };
    }

    fn rail(p: Plan, i: usize) !Port {
        const l = p.spec.layout;
        const q = l.channels.quantum;
        const group = i / 2 / q;
        const per_axis = l.channels.factors * (l.p / q);
        const axis = group / per_axis;
        const slot = p.routing.wires[axis].inverse[group % per_axis];
        const worker = p.assignment.rails[group];
        if (slot / (l.p / q) != worker) return error.InvalidAssignment;
        const off = axis * l.p + slot % (l.p / q) * q + i / 2 % q;
        return .{ .worker = worker, .slot = .{ .rail = 2 * off + i % 2 } };
    }

    fn driver(p: Plan, variable: schema.Variable) !Port {
        return switch (variable.source) {
            .free => |i| p.message(i, 0, false),
            .side => |i| p.message(p.spec.packet_base + i, 0, false),
            .rail => |i| blk: {
                const q = p.spec.layout.channels.quantum;
                if (p.assignment.transfer[i / 2 / q]) |link| break :blk p.message(link, i % (2 * q), false);
                break :blk p.rail(i);
            },
        };
    }

    fn install(p: *Plan, a: A) !void {
        const spec = p.spec;
        const l = spec.layout;
        const q = l.channels.quantum;
        for (p.assignment.moves) |v| {
            for (0..2 * q) |i| {
                const left = try p.rail(v.interval * 2 * q + i);
                const right = try p.message(v.link, i, true);
                try p.workers[left.worker].require(a, left, right);
            }
        }
        var cursor = spec.hidden;
        for (spec.program.gates, 0..) |g, k| {
            const task = spec.gate_base + k;
            const worker = p.assignment.assignment.owners[task];
            var inputs: [3]Ref = undefined;
            for (g.ids[0..g.arity], 0..) |id, i| {
                const x = try p.driver(spec.variables[id]);
                const send = try p.message(cursor, 0, true);
                try p.workers[x.worker].require(a, x, send);
                const recv = try p.message(cursor, 0, false);
                if (recv.worker != worker) return error.RemoteInstruction;
                inputs[i] = recv.slot;
                cursor += 1;
            }
            try p.workers[worker].checks.append(a, try .gate(g, inputs[0..g.arity]));
        }
        if (cursor != spec.packet_base) return error.InvalidAssignment;
        for (p.workers) |*w| {
            if (p.limits.kernel == .projected)
                w.local = try decoder.Program.compile(a, w.checks.items, p.limits.kernel.projected);
            const cost = try factor.Work.measure(w.checks.items.len, 2 * l.axes * l.p, l.channels.per_factor, 0);
            if (p.limits.kernel == .ram) {
                const b = p.limits.kernel.ram;
                if (cost.steps > b.steps or cost.words > b.words) return error.WorkerLimit;
            }
            p.steps = try math.add(u128, p.steps, cost.steps);
        }
    }

    pub fn verify(p: Plan, a: A, h: jobs.Hardware, term: pg.Program, d: trace.Device, b: Limits) !void {
        var q = try compile(a, h, term, d, b);
        defer q.deinit();
        if (!std.meta.eql(p.limits, b) or p.steps != q.steps or p.workers.len != q.workers.len or
            p.spec.hidden != q.spec.hidden or p.spec.packet_base != q.spec.packet_base or
            p.spec.side_base != q.spec.side_base or p.spec.gate_base != q.spec.gate_base)
            return error.InvalidInstructions;
        inline for (.{ "tasks", "messages", "variables" }) |name| {
            if (@field(p.spec, name).len != @field(q.spec, name).len) return error.InvalidInstructions;
            for (@field(p.spec, name), @field(q.spec, name)) |x, y| if (!std.meta.eql(x, y)) return error.InvalidInstructions;
        }
        if (!std.mem.eql(usize, p.spec.rails, q.spec.rails) or p.spec.tape.packets.len != q.spec.tape.packets.len) return error.InvalidInstructions;
        for (p.spec.tape.packets, q.spec.tape.packets) |x, y| if (!std.meta.eql(x, y)) return error.InvalidInstructions;
        try p.assignment.verify(a, h.layout, q.spec.public(), b.jobs);
        try p.routing.verify(a, h, p.assignment);
        for (p.workers, q.workers) |x, y| {
            if ((x.local == null) != (y.local == null)) return error.InvalidInstructions;
            if (x.local) |left| {
                const right = y.local.?;
                if (!std.mem.eql(u1, left.code, right.code) or left.pins.len != right.pins.len or left.visits != right.visits)
                    return error.InvalidInstructions;
                for (left.pins, right.pins) |u, v| if (!std.meta.eql(u, v)) return error.InvalidInstructions;
            }
            if (x.checks.items.len != y.checks.items.len) return error.InvalidInstructions;
            for (x.checks.items, y.checks.items) |s, t| if (!std.meta.eql(s, t)) return error.InvalidInstructions;
        }
    }

    pub fn word(p: Plan, a: A, ends: []const [2]u1, r: trace.Trace, hidden: []const u1) ![]u1 {
        const raw = try p.spec.fill(a, ends, r, hidden);
        defer a.free(raw);
        return p.assignment.word(a, raw, ends);
    }

    fn apply(p: Plan, a: A, ends: []const [2]u1, r: trace.Trace, w: []const u1) !i8 {
        const l = p.spec.layout;
        const c = l.channels;
        const raw = try p.assignment.recover(a, w, ends);
        defer a.free(raw);
        if (raw.len < p.spec.packet_base) return error.InvalidAssignment;
        try p.spec.tape.check(r, raw[p.spec.packet_base..]);
        const pins = try p.assignment.messages.pins(a, w);
        defer a.free(pins);
        const shared = try p.routing.tape.routeRows(u1, a, pins);
        defer a.free(shared);
        const width = c.per_factor;
        for (p.routing.pieces) |v| {
            const t = p.assignment.messages.links[v.link];
            const x = shared[t.message.from * width + v.send ..][0..v.len];
            const y = shared[t.message.to * width + v.receive ..][0..v.len];
            if (!std.mem.eql(u1, x, y)) return error.DifferentCopies;
            if (t.input < raw.len and !std.mem.eql(u1, x, raw[t.input + v.offset ..][0..v.len])) return error.InvalidPacket;
        }
        const size = 2 * l.axes * l.p;
        const rails = try a.alloc(u1, try math.mul(usize, size, c.factors));
        defer a.free(rails);
        for (p.routing.wires, 0..) |wire, k| {
            const n = c.factors * l.p;
            const pairs = try wire.routeRows([2]u1, a, ends[k * n ..][0..n]);
            defer a.free(pairs);
            for (pairs, 0..) |v, i| rails[(i / l.p) * size + 2 * (k * l.p + i % l.p) ..][0..2].* = v;
        }
        var sign: i8 = 1;
        for (p.workers, 0..) |worker, i| {
            const x = factor.Input{ .rail = rails[i * size ..][0..size], .shared = shared[i * width ..][0..width] };
            sign *= if (worker.local) |code| try code.run(x) else try p.limits.kernel.run(a, worker.checks.items, x);
        }
        return sign;
    }

    /// Check an externally supplied witness. Padding and rail failures
    /// are errors. A zero local table contributes the value zero.
    pub fn check(p: Plan, a: A, d: trace.Device, guesses: []const u128, r: trace.Trace, ends: []const [2]u1, w: []const u1) !i8 {
        try r.local(a, d, p.limits.trace, guesses);
        return p.apply(a, ends, r, w);
    }

    /// For every hidden assignment, copies, side messages, transferred
    /// rails and padding are determined. Check both the routed execution
    /// and its direct trivalent value for that assignment.
    fn one(p: Plan, a: A, r: trace.Trace, ends: []const [2]u1, hidden: []const u1) !i8 {
        const w = try p.word(a, ends, r, hidden);
        defer a.free(w);
        const value = try p.apply(a, ends, r, w);
        if (value != try p.spec.value(ends, r.output, hidden)) return error.IncorrectWorker;
        return value;
    }

    pub fn execute(p: Plan, a: A, d: trace.Device, guesses: []const u128, r: trace.Trace, ends: []const [2]u1, hidden: []const u1) !i8 {
        try r.local(a, d, p.limits.trace, guesses);
        return p.one(a, r, ends, hidden);
    }

    /// Enumerate internal assignments, leaving the rail endpoints and
    /// the old side receipt fixed. The budget counts assignments.
    pub fn sum(p: Plan, a: A, d: trace.Device, guesses: []const u128, r: trace.Trace, ends: []const [2]u1, remaining: *u128) !i128 {
        try r.local(a, d, p.limits.trace, guesses);
        return p.acceptedSum(a, r, ends, remaining);
    }

    fn acceptedSum(p: Plan, a: A, r: trace.Trace, ends: []const [2]u1, remaining: *u128) !i128 {
        const n = p.spec.hidden;
        if (n >= 127 or (@as(u128, 1) << @intCast(n)) > remaining.*) return error.AssignmentLimit;
        const count = @as(u128, 1) << @intCast(n);
        const bits = try a.alloc(u1, n);
        defer a.free(bits);
        var value: i128 = 0;
        var i: u128 = 0;
        while (i < count) : (i += 1) {
            for (bits, 0..) |*v, j| v.* = @truncate(i >> @intCast(j));
            value += try p.one(a, r, ends, bits);
        }
        remaining.* -= count;
        return value;
    }

    /// Exhaustive independent interpretation of the two-copy input.
    /// This uses every active word, including rejected nonzero pads.
    /// The output uses word-major order, followed by the exterior pins.
    pub fn spectrum(p: Plan, a: A, d: trace.Device, guesses: []const u128, r: trace.Trace, remaining: *u128) ![]i8 {
        try r.local(a, d, p.limits.trace, guesses);
        const E = (try p.spec.layout.shape()).rails;
        const ell = p.assignment.messages.active;
        if (E >= @bitSizeOf(usize) / 2 or ell >= @bitSizeOf(usize) - 2 * E) return error.AssignmentLimit;
        const count = @as(usize, 1) << @intCast(ell);
        const width = @as(usize, 1) << @intCast(2 * E);
        const visits = count * width;
        if (visits > remaining.*) return error.AssignmentLimit;
        const out = try a.alloc(i8, visits);
        errdefer a.free(out);
        const w = try a.alloc(u1, ell);
        defer a.free(w);
        const endpoints = try a.alloc([2]u1, E);
        defer a.free(endpoints);
        for (0..count) |k| {
            for (w, 0..) |*bit, j| bit.* = @truncate(k >> @intCast(ell - 1 - j));
            for (0..width) |x| {
                decodeRails(x, endpoints);
                out[k * width + x] = p.apply(a, endpoints, r, w) catch |err| switch (err) {
                    error.InvalidPadding, error.InvalidTransfer, error.InvalidPacket, error.DifferentCopies => 0,
                    else => return err,
                };
            }
        }
        remaining.* -= visits;
        return out;
    }

    pub fn contract(p: Plan, a: A, d: trace.Device, guesses: []const u128, r: trace.Trace, remaining: *u128) ![]i128 {
        try r.local(a, d, p.limits.trace, guesses);
        const n = (try p.spec.layout.shape()).rails;
        if (n >= @bitSizeOf(usize) / 2) return error.Overflow;
        const size = @as(usize, 1) << @intCast(2 * n);
        if (size > remaining.*) return error.AssignmentLimit;
        const out = try a.alloc(i128, size);
        errdefer a.free(out);
        const ends = try a.alloc([2]u1, n);
        defer a.free(ends);
        var budget = remaining.*;
        for (out, 0..) |*x, i| {
            decodeRails(i, ends);
            x.* = try p.acceptedSum(a, r, ends, &budget);
        }
        remaining.* = budget;
        return out;
    }
};

/// The first open bit is the most significant one.
pub fn decodeRails(index: usize, out: [][2]u1) void {
    var j = out.len;
    var v = index;
    while (j > 0) {
        j -= 1;
        out[j] = .{ @truncate(v >> 1), @truncate(v) };
        v >>= 2;
    }
}

pub fn identity(a: A, h: jobs.Hardware, ends: []const [2]u1, kernel: Kernel) !i8 {
    try kernel.validate();
    const l = h.layout;
    const s = try l.shape();
    if (ends.len != s.rails) return error.InvalidShape;
    const dest = try a.alloc(usize, s.per_axis);
    defer a.free(dest);
    for (dest, 0..) |*v, i| v.* = i / (l.p / l.channels.quantum);
    var wires = try h.wire.configure(a, dest);
    defer wires.deinit();
    const count = l.axes * l.p;
    const checks = try a.alloc(Check, count);
    defer a.free(checks);
    for (checks, 0..) |*c, i| c.* = .equal(.{ .rail = 2 * i }, .{ .rail = 2 * i + 1 });
    const input = try a.alloc(u1, try math.mul(usize, 2, s.rails));
    defer a.free(input);
    const zeros = try a.alloc(u1, l.channels.per_factor);
    defer a.free(zeros);
    @memset(zeros, 0);
    const T = l.channels.factors;
    for (0..l.axes) |k| {
        const n = T * l.p;
        const out = try wires.routeRows([2]u1, a, ends[k * n ..][0..n]);
        defer a.free(out);
        for (out, 0..) |v, i| input[(i / l.p) * 2 * count + 2 * (k * l.p + i % l.p) ..][0..2].* = v;
    }
    var value: i8 = 1;
    for (0..T) |i| value *= try kernel.run(a, checks, .{ .rail = input[2 * i * count ..][0 .. 2 * count], .shared = zeros });
    return value;
}

test "finite accepting count from independent workers, including a free variable" {
    const t = std.testing;
    const a = t.allocator;
    const l = jobs.Layout{ .axes = 1, .p = 1, .intervals = 1, .channels = .{ .factors = 2, .quantum = 1, .lambda = 16, .per_factor = 32 } };
    var h = try jobs.Hardware.init(a, l, .{});
    defer h.deinit();
    const d = trace.Device{ .mode = .side, .machine = .{ .bits = 8, .capacity = 1, .steps = 1, .code = &.{.{ .op = .accept }}, .input = &.{1} }, .outputs = &.{0} };
    const b = Limits{ .trace = .{ .tile = 8 } };
    const term = pg.Program{ .bits = 6, .pins = &.{ 0, 1, 2, 3, 4 }, .gates = &.{ .equal(0, 1), .equal(2, 3), .sign(4) } };
    var p = try Plan.compile(a, h, term, d, b);
    defer p.deinit();
    try p.verify(a, h, term, d, b);
    var r = try trace.Trace.issue(a, d, b.trace, &.{0});
    defer r.deinit();
    const ends = [_][2]u1{ .{ 1, 1 }, .{ 0, 0 } };
    try t.expectEqual(-1, try p.execute(a, d, &.{0}, r, &ends, &.{1}));
    try t.expectEqual(1, try identity(a, h, &ends, b.kernel));
    try t.expectEqual(0, try identity(a, h, &.{ .{ 1, 0 }, .{ 0, 0 } }, b.kernel));
    const w = try p.word(a, &ends, r, &.{0});
    defer a.free(w);
    w[p.assignment.messages.links[1].start] ^= 1;
    try t.expectEqual(0, try p.check(a, d, &.{0}, r, &ends, w));
    var budget: u128 = 32;
    const result = try p.contract(a, d, &.{0}, r, &budget);
    defer a.free(result);
    try t.expectEqual(0, budget);
    for (result, 0..) |x, i| try t.expectEqual(if ((i & 3) % 3 == 0 and (i >> 2) % 3 == 0) @as(i128, -2) else 0, x);
    try t.expectError(error.AssignmentLimit, p.contract(a, d, &.{0}, r, &budget));
    p.workers[0].checks.items[0].table[0] ^= 1;
    try t.expectError(error.InvalidInstructions, p.verify(a, h, term, d, b));
}

test "multi-tile side exchanges pass through both copies and the rail router" {
    const t = std.testing;
    const a = t.allocator;
    const l = jobs.Layout{ .axes = 1, .p = 8, .intervals = 1, .channels = .{ .factors = 2, .quantum = 8, .lambda = 512, .per_factor = 1024 } };
    var h = try jobs.Hardware.init(a, l, .{});
    defer h.deinit();
    const d = trace.Device{ .mode = .side, .machine = .{ .bits = 8, .capacity = 1, .steps = 1, .code = &.{.{ .op = .accept }}, .input = &.{1} }, .outputs = &.{0} };
    const limits = Limits{ .trace = .{ .tile = 4 } };
    var pins: [33]usize = undefined;
    for (&pins, 0..) |*x, i| x.* = i;
    const term = pg.Program{ .bits = 33, .pins = &pins, .gates = &.{.sign(32)} };
    var p = try Plan.compile(a, h, term, d, limits);
    defer p.deinit();
    try p.verify(a, h, term, d, limits);
    var r = try trace.Trace.issue(a, d, limits.trace, &.{0});
    defer r.deinit();
    const ends = [_][2]u1{.{ 0, 1 }} ** 16;
    try t.expectEqual(-1, try p.execute(a, d, &.{0}, r, &ends, &.{}));
    const w = try p.word(a, &ends, r, &.{});
    defer a.free(w);
    const id = p.spec.packet_base + 1;
    w[p.assignment.messages.links[id].start] ^= 1;
    try t.expectError(error.InvalidPacket, p.check(a, d, &.{0}, r, &ends, w));
}
