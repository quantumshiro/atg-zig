//! One memory access per row for the §15 side check. Each instruction
//! uses four fixed rows. Unused operand rows, rows after acceptance and
//! alignment padding read a reserved zero. Initialization starts from a
//! zero store and the trailing readout emits one checked bit per row.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const ram = @import("ram.zig");
const tiles = @import("feedback_tiles.zig");
const Row = tiles.Row;

fn add(x: usize, y: usize) !usize {
    return math.add(usize, x, y);
}
fn mul(x: usize, y: usize) !usize {
    return math.mul(usize, x, y);
}

pub const Mode = enum { controller, side, worker };
pub const Span = struct { first: usize, count: usize };
pub const Limits = struct {
    tile: usize,
    rows: usize = 1_048_576,
    traffic: usize = 4_194_304,
    capacity: usize = 4_194_304,
};
pub const Shape = struct {
    grid: tiles.Grid,
    code: usize,
    initial: usize,
    finish: usize,
    readout: usize,
    sentinel: usize,
    mask: u128,
};
pub const State = struct {
    pc: usize = 0,
    acc: u128 = 0,
    negative: bool = false,
    /// Zero until acceptance. Then the unique number of used steps.
    accepted: usize = 0,
    pointer: usize = 0,
};

pub fn opcode(i: ram.Instruction) u128 {
    return @as(u128, @intFromEnum(i.op)) + 16 * @as(u128, @intFromBool(i.indirect));
}

fn memory(op: ram.Op) bool {
    return switch (op) {
        .load, .store, .add, .sub, .xor, .@"and", .@"or", .less => true,
        else => false,
    };
}

const Port = struct {
    addr: usize,
    put: ?u128 = null,
};

pub const Device = struct {
    machine: ram.Machine,
    mode: Mode,
    /// Data addresses, not including the two code words per instruction.
    outputs: []const usize = &.{},
    readonly: []const Span = &.{},

    pub fn shape(d: Device, b: Limits) !Shape {
        const m = d.machine;
        if (m.bits < 5 or m.bits > 128 or m.code.len == 0 or m.steps == 0 or m.input.len > m.capacity)
            return error.InvalidMachine;
        if (b.tile == 0 or !math.isPowerOfTwo(b.tile)) return error.InvalidTile;
        const code = try mul(2, m.code.len);
        const init = try add(code, m.input.len);
        const end = try add(init, try mul(4, m.steps));
        const rows = try math.ceilPowerOfTwo(usize, @max(b.tile, try add(end, d.outputs.len)));
        const sentinel = try add(code, m.capacity);
        if (sentinel >= b.capacity) return error.CapacityLimit;
        const mask = @as(u128, math.maxInt(u128)) >> @as(u7, @intCast(128 - m.bits));
        if (sentinel > mask or rows - 1 > mask) return error.WordTooSmall;
        if (rows > b.rows) return error.RowLimit;
        const g = try tiles.Grid.init(rows, b.tile);
        if (g.traffic > b.traffic) return error.TrafficLimit;
        for (m.code) |v| {
            if (v.op == .guess and d.mode == .controller) return error.NondeterministicController;
            if (v.arg > mask or (v.indirect and !memory(v.op))) return error.InvalidInstruction;
        }
        for (m.input) |v| if (v > mask) return error.WordTooSmall;
        for (d.outputs) |v| if (v >= m.capacity) return error.InvalidOutput;
        for (d.readonly) |r| if (r.first > m.capacity or r.count > m.capacity - r.first) return error.InvalidSpan;
        return .{ .grid = g, .code = code, .initial = init, .finish = end, .readout = rows - d.outputs.len, .sentinel = sentinel, .mask = mask };
    }

    fn address(d: Device, s: Shape, st: State, t: usize) !Port {
        const m = d.machine;
        if (t < s.initial) {
            const value = if (t >= s.code) m.input[t - s.code] else if (t % 2 == 0) opcode(m.code[t / 2]) else m.code[t / 2].arg;
            return .{ .addr = t, .put = value };
        }
        if (t >= s.readout) return .{ .addr = s.code + d.outputs[t - s.readout] };
        const idle = Port{ .addr = s.sentinel };
        if (t >= s.finish or st.accepted != 0) return idle;
        if (st.pc >= m.code.len) return error.Rejected;
        const i = m.code[st.pc];
        switch ((t - s.initial) % 4) {
            0 => return .{ .addr = 2 * st.pc },
            1 => return .{ .addr = 2 * st.pc + 1 },
            2 => {
                if (!i.indirect) return idle;
                if (i.arg >= m.capacity) return error.Rejected;
                return .{ .addr = s.code + @as(usize, @intCast(i.arg)) };
            },
            else => {
                if (!memory(i.op)) return idle;
                const addr = if (i.indirect) st.pointer else i.arg;
                if (addr >= m.capacity) return error.Rejected;
                if (i.op == .store) for (d.readonly) |r| {
                    if (r.first <= addr and addr - r.first < r.count) return error.ReadOnly;
                };
                return .{ .addr = s.code + @as(usize, @intCast(addr)), .put = if (i.op == .store) st.acc else null };
            },
        }
    }

    fn step(d: Device, s: Shape, st: State, t: usize, row: Row, guesses: []const u128) !State {
        const m = d.machine;
        const op = try d.address(s, st, t);
        const v = row.before;
        if (row.address != op.addr or row.time != t or row.write != (op.put != null) or row.after != (op.put orelse v) or v > s.mask or (op.addr == s.sentinel and v != 0)) return error.InvalidAccess;
        if (t < s.initial) {
            if (v != 0) return error.InvalidInitialization;
            return st;
        }
        if (t >= s.finish) {
            if (st.accepted == 0) return error.Rejected;
            if (t >= s.readout and v > 1) return error.InvalidOutput;
            return st;
        }
        const local = t - s.initial;
        const k = local / 4;
        const guess = guesses[k];
        if (st.accepted != 0) {
            if (guess != 0) return error.InvalidGuess;
            return st;
        }
        const i = m.code[st.pc];
        if (guess > s.mask or (i.op != .guess and guess != 0)) return error.InvalidGuess;
        var next = st;
        switch (local % 4) {
            0 => if (v != opcode(i)) return error.InvalidInstruction else return st,
            1 => if (v != i.arg) return error.InvalidInstruction else return st,
            2 => {
                if (i.indirect) {
                    if (v >= m.capacity) return error.Rejected;
                    next.pointer = @intCast(v);
                }
                return next;
            },
            else => {},
        }
        next.pointer = 0;
        next.pc += 1;
        switch (i.op) {
            .accept => {
                if (st.negative and d.mode != .worker) return error.NegativeTrace;
                next.accepted = k + 1;
            },
            .reject => return error.Rejected,
            .guess => next.acc = guess,
            .sign => if (st.acc & 1 != 0) {
                next.negative = !st.negative;
            },
            .constant => next.acc = i.arg,
            .load => next.acc = v,
            .store => {},
            .add => next.acc = (st.acc +% v) & s.mask,
            .sub => next.acc = (st.acc -% v) & s.mask,
            .xor => next.acc = st.acc ^ v,
            .@"and" => next.acc = st.acc & v,
            .@"or" => next.acc = st.acc | v,
            .less => next.acc = @intFromBool(st.acc < v),
            .shl => next.acc = if (i.arg >= m.bits) 0 else (st.acc << @intCast(i.arg)) & s.mask,
            .shr => next.acc = if (i.arg >= m.bits) 0 else st.acc >> @intCast(i.arg),
            .branch_zero => if (st.acc == 0) {
                if (i.arg >= m.code.len) return error.Rejected;
                next.pc = @intCast(i.arg);
            },
        }
        return next;
    }
};

pub const Trace = struct {
    allocator: A,
    shape: Shape,
    states: []State,
    rows: []Row,
    /// One processor boundary between each pair of consecutive tiles.
    borders: []State,
    tape: tiles.Tape,
    output: []u1,

    pub fn deinit(v: *Trace) void {
        v.allocator.free(v.states);
        v.allocator.free(v.rows);
        v.allocator.free(v.borders);
        v.tape.deinit();
        v.allocator.free(v.output);
        v.* = undefined;
    }

    pub fn issue(a: A, d: Device, b: Limits, guesses: []const u128) !Trace {
        const s = try d.shape(b);
        if (guesses.len != d.machine.steps) return error.InvalidShape;
        const mem = try a.alloc(u128, s.sentinel + 1);
        defer a.free(mem);
        @memset(mem, 0);
        const rows = try a.alloc(Row, s.grid.rows);
        errdefer a.free(rows);
        const states = try a.alloc(State, try add(s.grid.rows, 1));
        errdefer a.free(states);
        const output = try a.alloc(u1, d.outputs.len);
        errdefer a.free(output);
        const borders = try a.alloc(State, s.grid.tiles - 1);
        errdefer a.free(borders);
        states[0] = .{};
        for (rows, 0..) |*r, i| {
            const w = try d.address(s, states[i], i);
            const v = mem[w.addr];
            r.* = .{ .address = w.addr, .time = i, .before = v, .after = w.put orelse v, .write = w.put != null };
            states[i + 1] = try d.step(s, states[i], i, r.*, guesses);
            mem[w.addr] = r.after;
            if (i >= s.readout) output[i - s.readout] = @intCast(v);
        }
        if (states[rows.len].accepted == 0) return error.Rejected;
        for (borders, 1..) |*st, u| st.* = states[u * s.grid.tile];
        return .{ .allocator = a, .shape = s, .states = states, .rows = rows, .borders = borders, .output = output, .tape = try .issue(a, s.grid, s.sentinel + 1, rows, b.traffic) };
    }

    pub fn sign(v: Trace) i8 {
        return if (v.states[v.states.len - 1].negative) -1 else 1;
    }

    /// Verify state transitions using only the requested tile and
    /// its adjacent boundary messages. Memory is checked separately.
    pub fn processor(v: Trace, d: Device, b: Limits, guesses: []const u128, u: usize) !void {
        try v.tile(d, try d.shape(b), guesses, u);
    }

    fn tile(v: Trace, d: Device, s: Shape, guesses: []const u128, u: usize) !void {
        if (u >= s.grid.tiles or guesses.len != d.machine.steps or !std.meta.eql(v.shape, s) or
            v.states.len != s.grid.rows + 1 or v.rows.len != s.grid.rows or v.borders.len != s.grid.tiles - 1 or
            v.output.len != d.outputs.len) return error.InvalidShape;
        const lo = u * s.grid.tile;
        const hi = lo + s.grid.tile;
        const start = if (u == 0) State{} else v.borders[u - 1];
        if (!std.meta.eql(start, v.states[lo]) or (u + 1 < s.grid.tiles and !std.meta.eql(v.states[hi], v.borders[u])))
            return error.InvalidBoundary;
        for (lo..hi) |i| {
            const result = try d.step(s, v.states[i], i, v.rows[i], guesses);
            if (!std.meta.eql(result, v.states[i + 1])) return error.InvalidState;
            if (i >= s.readout and v.rows[i].before != v.output[i - s.readout]) return error.InvalidOutput;
        }
        if (hi == s.grid.rows and v.states[hi].accepted == 0) return error.Rejected;
    }

    /// Check every tile locally. All cross-tile data pass through the
    /// typed processor borders and the sorted-memory exchange tape.
    pub fn local(v: Trace, a: A, d: Device, b: Limits, guesses: []const u128) !void {
        const s = try d.shape(b);
        for (0..s.grid.tiles) |u| {
            try v.tile(d, s, guesses, u);
            try v.tape.local(a, s.grid, s.sentinel + 1, u, v.rows[u * s.grid.tile ..][0..s.grid.tile]);
        }
    }

    pub fn verify(v: Trace, a: A, d: Device, b: Limits, guesses: []const u128) !void {
        const s = try d.shape(b);
        for (0..s.grid.tiles) |u| try v.tile(d, s, guesses, u);
        try v.tape.verify(a, s.grid, s.sentinel + 1, v.rows);
    }

    /// Erase initialization, idle and trailing accesses and compare
    /// with the library's independent variable-length RAM verifier.
    pub fn agrees(v: Trace, a: A, d: Device, b: Limits, guesses: []const u128) !bool {
        try v.verify(a, d, b, guesses);
        try v.local(a, d, b, guesses);
        const s = v.shape;
        var rows: std.ArrayList(Row) = .empty;
        defer rows.deinit(a);
        for (v.rows[s.initial..s.finish]) |r| {
            if (r.address == s.sentinel) continue;
            var x = r;
            x.time = rows.items.len;
            try rows.append(a, x);
        }
        return d.machine.verify(a, guesses, .{ .allocator = a, .accesses = rows.items, .steps = v.states[s.finish].accepted, .sign = v.sign() });
    }
};

test "padded one-access machine checks signed branching, guesses, indirect words and delivery" {
    const t = std.testing;
    const a = t.allocator;
    const machine = ram.Machine{ .bits = 16, .steps = 12, .capacity = 4, .input = &.{ 2, 1 }, .code = &.{
        .{ .op = .guess },  .{ .op = .store, .arg = 0, .indirect = true }, .{ .op = .less, .arg = 1 }, .{ .op = .branch_zero, .arg = 6 },
        .{ .op = .accept }, .{ .op = .reject },                            .{ .op = .load, .arg = 2 }, .{ .op = .sign },
        .{ .op = .accept },
    } };
    var d = Device{ .machine = machine, .mode = .worker, .outputs = &.{ 2, 1 }, .readonly = &.{.{ .first = 0, .count = 2 }} };
    const b = Limits{ .tile = 8 };
    var guesses = [_]u128{0} ** 12;
    guesses[0] = 1;
    var v = try Trace.issue(a, d, b, &guesses);
    defer v.deinit();
    try t.expectEqual(-1, v.sign());
    try t.expectEqualSlices(u1, &.{ 1, 1 }, v.output);
    try t.expect(try v.agrees(a, d, b, &guesses));
    v.borders[1].pc += 1;
    try t.expectError(error.InvalidBoundary, v.verify(a, d, b, &guesses));
    v.borders[1].pc -= 1;
    v.output[1] ^= 1;
    try t.expectError(error.InvalidOutput, v.verify(a, d, b, &guesses));
    d.mode = .side;
    try t.expectError(error.NegativeTrace, Trace.issue(a, d, b, &guesses));
    guesses[0] = 0;
    guesses[11] = 1;
    try t.expectError(error.InvalidGuess, Trace.issue(a, d, b, &guesses));
    guesses[11] = 0;
    var positive = try Trace.issue(a, d, b, &guesses);
    defer positive.deinit();
    try t.expect(try positive.agrees(a, d, b, &guesses));
    d.readonly = &.{.{ .first = 0, .count = 3 }};
    try t.expectError(error.ReadOnly, Trace.issue(a, d, b, &guesses));
    d.mode = .controller;
    try t.expectError(error.NondeterministicController, Trace.issue(a, d, b, &guesses));
}

test "deterministic controller checks every instruction fetch and zero idle row" {
    const a = std.testing.allocator;
    const d = Device{ .mode = .controller, .machine = .{ .bits = 16, .steps = 8, .capacity = 3, .input = &.{1}, .code = &.{
        .{ .op = .constant, .arg = 65535 }, .{ .op = .add, .arg = 0 }, .{ .op = .store, .arg = 1 }, .{ .op = .load, .arg = 0 }, .{ .op = .store, .arg = 2 }, .{ .op = .accept },
    } }, .outputs = &.{ 1, 2 } };
    const b = Limits{ .tile = 16 };
    var v = try Trace.issue(a, d, b, &@as([8]u128, @splat(0)));
    defer v.deinit();
    try std.testing.expect(try v.agrees(a, d, b, &@as([8]u128, @splat(0))));
    try std.testing.expectEqualSlices(u1, &.{ 0, 1 }, v.output);
    v.rows[v.shape.finish - 1].before = 1;
    try std.testing.expectError(error.InvalidAccess, v.verify(a, d, b, &@as([8]u128, @splat(0))));
}
