//! Compile a trivalent term to a public list of main and tile jobs.
//! Each hidden variable has one independent self-message. Outgoing
//! copies to gate inputs are constrained by the owning variable task.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const pg = @import("program.zig");
const jobs = @import("feedback_jobs.zig");
const pack = @import("feedback_packing.zig");
const tiles = @import("feedback_tiles.zig");
const trace = @import("feedback_trace.zig");
const transport = @import("feedback_transport.zig");
fn add(x: usize, y: usize) !usize {
    return math.add(usize, x, y);
}
fn mul(x: usize, y: usize) !usize {
    return math.mul(usize, x, y);
}

pub const Driver = union(enum) { rail: usize, side: usize, free: usize };

pub const Variable = struct {
    task: usize,
    source: Driver,

    fn value(v: Variable, rails: []const [2]u1, pins: []const u1, hidden: []const u1) u1 {
        return switch (v.source) {
            .rail => |i| rails[i / 2][i % 2],
            .side => |i| pins[i],
            .free => |i| hidden[i],
        };
    }
};

pub const Schema = struct {
    allocator: A,
    layout: jobs.Layout,
    /// The program is borrowed. Its pins are paired rails, then side bits.
    program: pg.Program,
    tasks: []jobs.Task,
    rails: []usize,
    messages: []pack.Message,
    variables: []Variable,
    hidden: usize,
    gate_base: usize,
    side_base: usize,
    /// First transport packet, in both link and raw bit order.
    packet_base: usize,
    tape: transport.Transport,

    pub fn deinit(s: *Schema) void {
        s.allocator.free(s.tasks);
        s.allocator.free(s.rails);
        s.allocator.free(s.messages);
        s.allocator.free(s.variables);
        s.tape.deinit();
        s.* = undefined;
    }

    pub fn public(s: Schema) jobs.Jobs {
        return .{ .tasks = s.tasks, .owners = s.rails, .messages = s.messages };
    }

    pub fn init(a: A, l: jobs.Layout, p: pg.Program, d: trace.Device, b: trace.Limits) !Schema {
        const z = try l.shape();
        const q = l.channels.quantum;
        const g = try d.shape(b);
        const fields = try mul(2, z.rails);
        const width = d.outputs.len;
        if (p.pins.len != try add(fields, width)) return error.InvalidShape;
        try p.validate(a);
        const hidden = p.bits - p.pins.len;
        const after = try add(z.intervals, width);
        const gate = try add(after, hidden);
        const side = try add(gate, p.gates.len);
        const tasks = try a.alloc(jobs.Task, try add(side, g.grid.tiles));
        errdefer a.free(tasks);
        @memset(tasks, .{ .work = 1 });
        const rails = try a.alloc(usize, z.intervals);
        errdefer a.free(rails);
        for (rails, 0..) |*x, i| {
            x.* = i;
            tasks[i].work = try add(1, try mul(2, q));
        }
        const variables = try a.alloc(Variable, p.bits);
        errdefer a.free(variables);
        const fixed = try a.alloc(bool, p.bits);
        defer a.free(fixed);
        @memset(fixed, false);
        for (p.pins[0..fields], 0..) |i, j| {
            fixed[i] = true;
            variables[i] = .{ .task = j / 2 / q, .source = .{ .rail = j } };
        }
        const ranges = try a.alloc(tiles.Range, width);
        defer a.free(ranges);
        for (p.pins[fields..], ranges, 0..) |i, *v, j| {
            fixed[i] = true;
            const job = z.intervals + j;
            variables[i] = .{ .task = job, .source = .{ .side = j } };
            v.* = .{ .task = job, .offset = 0, .bits = 1, .control = true };
        }
        var tape = try transport.Transport.init(a, g, d.machine.bits, side, ranges);
        errdefer tape.deinit();
        const local = try tape.localBound();
        const process = try mul(g.grid.tile, try add(g.grid.layers, 8));
        for (tasks[side..]) |*x| x.* = .{ .work = try add(local, process), .header = 1 + g.grid.layers };
        var links: std.ArrayList(pack.Message) = .empty;
        defer links.deinit(a);
        for (fixed, 0..) |is_pin, i| {
            if (is_pin) continue;
            const id = links.items.len;
            const job = after + id;
            variables[i] = .{ .task = job, .source = .{ .free = id } };
            try links.append(a, .{ .from = job, .to = job, .bits = 1 });
        }
        for (p.gates, 0..) |h, i| {
            tasks[gate + i] = .{ .work = 4, .header = 8 };
            for (h.ids[0..h.arity]) |id| {
                const u = variables[id].task;
                tasks[u].work = try add(tasks[u].work, 1);
                try links.append(a, .{ .from = u, .to = gate + i, .bits = 1 });
            }
        }
        const packet_base = links.items.len;
        for (tape.packets) |x| try links.append(a, x.message);
        return .{ .allocator = a, .layout = l, .program = p, .tasks = tasks, .rails = rails, .messages = try links.toOwnedSlice(a), .variables = variables, .hidden = hidden, .gate_base = gate, .side_base = side, .packet_base = packet_base, .tape = tape };
    }

    /// Complete the free assignment to all internal wires before the
    /// transport and ordered-pair packing. Hidden bits occur first.
    pub fn fill(s: Schema, a: A, rails: []const [2]u1, r: trace.Trace, hidden: []const u1) ![]u1 {
        if (rails.len != (try s.layout.shape()).rails or r.output.len != s.tape.output or hidden.len != s.hidden)
            return error.InvalidShape;
        const bits = try a.alloc(u1, try add(s.packet_base, s.tape.bits));
        errdefer a.free(bits);
        @memcpy(bits[0..s.hidden], hidden);
        var ptr = s.hidden;
        for (s.program.gates) |g| for (g.ids[0..g.arity]) |id| {
            bits[ptr] = s.variables[id].value(rails, r.output, hidden);
            ptr += 1;
        };
        try s.tape.write(r, bits[s.packet_base..]);
        return bits;
    }

    pub fn value(s: Schema, rails: []const [2]u1, pins: []const u1, hidden: []const u1) !i8 {
        if (rails.len != (try s.layout.shape()).rails or pins.len != s.tape.output or hidden.len != s.hidden)
            return error.InvalidShape;
        var result: i8 = 1;
        for (s.program.gates) |g| {
            var index: usize = 0;
            for (g.ids[0..g.arity]) |id| index = index * 2 + s.variables[id].value(rails, pins, hidden);
            result *= g.data[index];
        }
        return result;
    }
};

test "two different unused hidden bits and a signed lookup survive compilation" {
    const t = std.testing;
    const a = t.allocator;
    const p = pg.Program{ .bits = 5, .pins = &.{ 0, 1, 2 }, .gates = &.{ .equal(0, 1), .sign(2) } };
    const l = jobs.Layout{ .axes = 1, .p = 1, .intervals = 1, .channels = .{ .factors = 1, .quantum = 1, .lambda = 8, .per_factor = 16 } };
    const d = trace.Device{ .mode = .side, .machine = .{ .bits = 8, .capacity = 1, .steps = 1, .code = &.{.{ .op = .accept }}, .input = &.{1} }, .outputs = &.{0} };
    const b = trace.Limits{ .tile = 8 };
    var s = try Schema.init(a, l, p, d, b);
    defer s.deinit();
    var r = try trace.Trace.issue(a, d, b, &.{0});
    defer r.deinit();
    const x = try s.fill(a, &.{.{ 1, 1 }}, r, &.{ 1, 0 });
    defer a.free(x);
    try t.expectEqualSlices(u1, &.{ 1, 0, 1, 1, 1, 1 }, x);
    try t.expectEqual(-1, try s.value(&.{.{ 1, 1 }}, r.output, &.{ 0, 1 }));
    try t.expectEqual(0, try s.value(&.{.{ 0, 1 }}, r.output, &.{ 0, 1 }));
}
