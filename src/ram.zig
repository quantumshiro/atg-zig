//! A finite signed word machine for §9.1. It has one accumulator, a
//! read-only instruction area and a separate data region. The verifier
//! checks the processor locally and delegates memory consistency to a sort.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const routing = @import("routing.zig");
const Access = routing.Access;

pub const Op = enum(u4) {
    accept,
    reject,
    guess,
    sign,
    constant,
    load,
    store,
    add,
    sub,
    xor,
    @"and",
    @"or",
    shl,
    shr,
    less,
    branch_zero,
};

pub const Instruction = struct {
    op: Op,
    /// Data address for operations with a memory operand. For shifts
    /// and constants use the immediate value, for branches a program index.
    arg: u128 = 0,
    indirect: bool = false,

    fn opcode(i: Instruction) u128 {
        return @as(u128, @intFromEnum(i.op)) + if (i.indirect) @as(u128, 16) else 0;
    }
    fn memoryOperand(i: Instruction) bool {
        return switch (i.op) {
            .load, .store, .add, .sub, .xor, .@"and", .@"or", .less => true,
            else => false,
        };
    }
};

pub const Trace = struct {
    allocator: Allocator,
    sign: i8,
    steps: usize,
    accesses: []Access,
    pub fn deinit(self: *Trace) void {
        self.allocator.free(self.accesses);
        self.* = undefined;
    }
};

const Bus = struct {
    allocator: Allocator,
    memory: ?[]u128 = null,
    claimed: []const Access = &.{},
    log: std.ArrayList(Access) = .empty,
    index: usize = 0,

    fn access(self: *Bus, addr: usize, value: ?u128) !u128 {
        defer self.index += 1;
        if (self.memory) |mem| {
            const before = mem[addr];
            const after = value orelse before;
            try self.log.append(self.allocator, .{ .address = addr, .time = self.index, .before = before, .after = after, .write = value != null });
            mem[addr] = after;
            return before;
        }
        if (self.index >= self.claimed.len) return error.InvalidTrace;
        const r = self.claimed[self.index];
        if (r.address != addr or r.time != self.index or r.write != (value != null) or r.after != (value orelse r.before)) return error.InvalidTrace;
        return r.before;
    }
};

pub const Machine = struct {
    bits: u8,
    capacity: usize,
    steps: usize,
    code: []const Instruction,
    input: []const u128,

    fn mask(self: Machine) u128 {
        return @as(u128, math.maxInt(u128)) >> @intCast(128 - self.bits);
    }
    fn prepare(self: Machine, a: Allocator, full: bool) ![]u128 {
        if (self.bits < 5 or self.bits > 128 or self.steps == 0 or self.code.len == 0 or self.input.len > self.capacity) return error.InvalidMachine;
        const start = try math.mul(usize, self.code.len, 2);
        const len = try math.add(usize, start, self.capacity);
        if (len - 1 > self.mask() or @as(u128, self.steps) * 4 - 1 > self.mask()) return error.WordTooSmall;
        const data = try a.alloc(u128, if (full) len else start + self.input.len);
        errdefer a.free(data);
        for (self.code, 0..) |instr, i| {
            if (instr.arg > self.mask() or (instr.indirect and !instr.memoryOperand())) return error.InvalidInstruction;
            data[2 * i] = instr.opcode();
            data[2 * i + 1] = instr.arg;
        }
        for (self.input) |v| if (v > self.mask()) return error.WordTooSmall;
        @memcpy(data[start..][0..self.input.len], self.input);
        @memset(data[start + self.input.len ..], 0);
        return data;
    }
    fn dataAddress(self: Machine, word: u128) !usize {
        if (word >= self.capacity) return error.Rejected;
        return 2 * self.code.len + @as(usize, @intCast(word));
    }

    const End = struct { sign: i8, steps: usize };
    fn process(self: Machine, bus: *Bus, guesses: []const u128) !End {
        if (guesses.len != self.steps) return error.InvalidShape;
        var acc: u128 = 0;
        var pc: usize = 0;
        var sign: i8 = 1;
        for (guesses, 0..) |guess, step| {
            if (pc >= self.code.len or guess > self.mask()) return error.Rejected;
            const instr = self.code[pc];
            if (try bus.access(2 * pc, null) != instr.opcode()) return error.InvalidTrace;
            const arg = try bus.access(2 * pc + 1, null);
            if (arg != instr.arg) return error.InvalidTrace;
            if (instr.op != .guess and guess != 0) return error.Rejected;
            pc += 1;
            var operand = arg;
            if (instr.memoryOperand()) {
                var address = try self.dataAddress(arg);
                if (instr.indirect) address = try self.dataAddress(try bus.access(address, null));
                operand = try bus.access(address, if (instr.op == .store) acc else null);
            }
            switch (instr.op) {
                .accept => {
                    for (guesses[step + 1 ..]) |word| if (word != 0) return error.Rejected;
                    return .{ .sign = sign, .steps = step + 1 };
                },
                .reject => return error.Rejected,
                .guess => acc = guess,
                .sign => if (acc & 1 != 0) {
                    sign = -sign;
                },
                .constant, .load => acc = operand,
                .store => {},
                .add => acc = (acc +% operand) & self.mask(),
                .sub => acc = (acc -% operand) & self.mask(),
                .xor => acc ^= operand,
                .@"and" => acc &= operand,
                .@"or" => acc |= operand,
                .shl => acc = if (operand >= self.bits) 0 else (acc << @intCast(operand)) & self.mask(),
                .shr => acc = if (operand >= self.bits) 0 else acc >> @intCast(operand),
                .less => acc = @intFromBool(acc < operand),
                .branch_zero => if (acc == 0) {
                    if (operand >= self.code.len) return error.Rejected;
                    pc = @intCast(operand);
                },
            }
        }
        return error.Rejected;
    }

    /// A proposed execution has a word slot at every step. Unused slots,
    /// including those after halt, must be zero. Rejected paths return null.
    pub fn execute(self: Machine, a: Allocator, guesses: []const u128) !?Trace {
        const data = try self.prepare(a, true);
        defer a.free(data);
        var bus = Bus{ .allocator = a, .memory = data };
        defer bus.log.deinit(a);
        const end = self.process(&bus, guesses) catch |err| switch (err) {
            error.Rejected => return null,
            else => return err,
        };
        return .{ .allocator = a, .sign = end.sign, .steps = end.steps, .accesses = try bus.log.toOwnedSlice(a) };
    }

    /// Program words followed by the input. All addresses beyond this
    /// prefix are implicitly zero up to the declared capacity.
    pub fn image(self: Machine, a: Allocator) ![]u128 {
        return self.prepare(a, false);
    }

    pub fn verify(self: Machine, a: Allocator, guesses: []const u128, trace: Trace) !bool {
        const initial = try self.image(a);
        defer a.free(initial);
        if (!try self.processor(a, guesses, trace)) return false;
        return routing.memoryTrace(a, initial, 2 * self.code.len + self.capacity, trace.accesses);
    }

    /// Check only local transitions, instruction fetches and padding.
    /// The caller must additionally check sorted memory adjacency.
    pub fn checkProcessor(self: Machine, a: Allocator, guesses: []const u128, trace: Trace) !bool {
        const words = try self.image(a);
        defer a.free(words);
        return self.processor(a, guesses, trace);
    }

    fn processor(self: Machine, a: Allocator, guesses: []const u128, trace: Trace) !bool {
        if (trace.steps > self.steps or trace.accesses.len > @as(u128, trace.steps) * 4) return false;
        for (trace.accesses) |r| if (r.before > self.mask() or r.after > self.mask()) return false;
        var bus = Bus{ .allocator = a, .claimed = trace.accesses };
        const end = self.process(&bus, guesses) catch |err| switch (err) {
            error.InvalidTrace, error.InvalidShape, error.Rejected => return false,
            else => return err,
        };
        return end.sign == trace.sign and end.steps == trace.steps and bus.index == trace.accesses.len;
    }
};

test "signed bounded computation checks instruction fetch, indirect memory and traces" {
    const t = std.testing;
    const a = t.allocator;
    const m = Machine{ .bits = 6, .steps = 10, .capacity = 4, .input = &.{ 2, 5 }, .code = &.{
        .{ .op = .guess },                 .{ .op = .store, .arg = 0, .indirect = true }, .{ .op = .less, .arg = 1 },
        .{ .op = .branch_zero, .arg = 7 }, .{ .op = .load, .arg = 2 },                    .{ .op = .sign },
        .{ .op = .accept },                .{ .op = .reject },
    } };
    var total: i128 = 0;
    var accepted: usize = 0;
    var guesses: [10]u128 = @splat(0);
    for (0..64) |i| {
        guesses[0] = i;
        var run = try m.execute(a, &guesses) orelse continue;
        defer run.deinit();
        try t.expect(try m.verify(a, &guesses, run));
        total += run.sign;
        accepted += 1;
        run.sign = -run.sign;
        try t.expect(!try m.verify(a, &guesses, run));
        run.sign = -run.sign;
        run.accesses[5].after ^= 1;
        try t.expect(!try m.verify(a, &guesses, run));
    }
    try t.expectEqual(5, accepted);
    try t.expectEqual(1, total);
    guesses[0] = 0;
    guesses[9] = 1;
    try t.expect(try m.execute(a, &guesses) == null);
}

test "fixed-width arithmetic wraps and a nonterminating branch is rejected" {
    const a = std.testing.allocator;
    const m = Machine{ .bits = 5, .steps = 6, .capacity = 1, .input = &.{1}, .code = &.{
        .{ .op = .constant, .arg = 31 }, .{ .op = .add }, .{ .op = .branch_zero, .arg = 4 }, .{ .op = .reject }, .{ .op = .accept },
    } };
    var run = (try m.execute(a, &@as([6]u128, @splat(0)))).?;
    defer run.deinit();
    try std.testing.expectEqual(4, run.steps);
    var loop = m;
    loop.code = &.{.{ .op = .branch_zero, .arg = 0 }};
    try std.testing.expect(try loop.execute(a, &@as([6]u128, @splat(0))) == null);
}
