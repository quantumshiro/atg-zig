//! Uniform, bounded-step signed RAM verifier for §§11 and 13. Code and input
//! bits are pins. Four possible accesses per step are kept in fixed
//! slots. Absent slots have just one encoding.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const ram = @import("ram.zig");
const rtl = @import("routing.zig");
const tagRam = @import("tag_ram.zig");
const delayed = @import("tag_route_delayed.zig");
const packed_sort = @import("tag_route_sort_net.zig");
const sort = @import("tag_sort.zig");
const net = sort.net;
const words = @import("tag_word.zig");
const Word = words.Word;
const Logic = words.Logic;
const Op = ram.Op;
const Machine = ram.Machine;

const Decode = struct {
    flags: [16]usize,
    memory: usize,
    indirect: usize,
    fn at(d: Decode, op: Op) usize {
        return d.flags[@intFromEnum(op)];
    }
    fn init(u: Logic, x: Word) !Decode {
        for (x[0 .. u.bits - 5]) |bit| try u.b.fix(bit, 0);
        var d = Decode{ .flags = undefined, .memory = u.zero, .indirect = x[u.bits - 5] };
        for (&d.flags, 0..) |*flag, i| {
            const code = try u.constWord(i);
            flag.* = try u.eq(x[u.bits - 4 ..], code[u.bits - 4 ..]);
        }
        for ([_]Op{ .load, .store, .add, .sub, .xor, .@"and", .@"or", .less }) |op| d.memory = try u.either(d.memory, d.at(op));
        try u.implies(d.indirect, d.memory);
        return d;
    }
};

const State = struct { active: usize, pc: Word, acc: Word };

const Cpu = struct {
    u: Logic,
    stride: usize,
    raw: []usize,
    n: usize = 0,
    clock: usize = 0,
    head: usize = 0,
    reads: []const rtl.Access,
    capacity: Word,
    stop: Word,
    base: Word,
    zeroes: Word,
    incr: Word,

    fn write(c: *Cpu, inactive: usize, address: Word, phase: usize, time: Word, write_bit: usize, before: Word, after: Word) !void {
        const stride = c.stride;
        if (stride > c.raw.len - c.n) return error.InvalidLayout;
        const dst = c.raw[c.n..][0..stride];
        c.n += stride;
        const w = c.u.bits;
        dst[0] = inactive;
        @memcpy(dst[1..][0..w], address);
        dst[1 + w] = phase;
        @memcpy(dst[2 + w ..][0..w], time);
        dst[2 + 2 * w] = write_bit;
        @memcpy(dst[3 + 2 * w ..][0..w], before);
        @memcpy(dst[3 + 3 * w ..], after);
    }
    fn access(c: *Cpu, enable: usize, where: Word, store: usize, value: Word) !Word {
        const u = c.u;
        // The cursor is only for assigning witness values. The circuit
        // always has four access slots and identical gates at every step.
        var v: u128 = 0;
        if (u.b.value(enable) == 1) {
            if (c.head >= c.reads.len) return error.InvalidTrace;
            v = c.reads[c.head].before;
            c.head += 1;
        }
        const old = try u.guess(v, enable);
        const new = try u.choose(store, value, old);
        const addr = try u.mask(enable, where);
        const time = try u.mask(enable, try u.constWord(c.clock));
        try c.write(try u.inv(enable), addr, enable, time, store, old, new);
        c.clock += 1;
        return old;
    }

    fn step(c: *Cpu, state: State, guessed: u128) !State {
        const u = c.u;
        const b = u.b;
        const pc = state.pc;
        const x = state.acc;
        const active = state.active;
        try u.implies(active, try b.lt(pc, c.stop, u.zero));
        const index = try u.add(pc, pc, false);
        const opcode = try c.access(active, index, u.zero, c.zeroes);
        const arg = try c.access(active, try u.add(index, c.incr, false), u.zero, c.zeroes);
        const d = try Decode.init(u, opcode);
        try b.fix(d.at(.reject), 0);
        const guess = try u.guess(guessed, d.at(.guess));

        try u.implies(d.memory, try b.lt(arg, c.capacity, u.zero));
        const at = try c.access(d.indirect, try u.add(c.base, arg, false), u.zero, c.zeroes);
        try u.implies(d.indirect, try b.lt(at, c.capacity, u.zero));
        const address = try u.choose(d.indirect, at, arg);
        const data = try c.access(d.memory, try u.add(c.base, address, false), d.at(.store), x);
        const y = try u.choose(d.memory, data, arg);
        try b.sign(try u.both(d.at(.sign), x[u.bits - 1]));

        var z = try u.choose(d.at(.guess), guess, x);
        z = try u.choose(try u.either(d.at(.constant), d.at(.load)), y, z);
        z = try u.choose(d.at(.add), try u.add(x, y, false), z);
        z = try u.choose(d.at(.sub), try u.add(x, y, true), z);
        z = try u.choose(d.at(.xor), try u.bitOp(x, y, .xor), z);
        z = try u.choose(d.at(.@"and"), try u.bitOp(x, y, .@"and"), z);
        z = try u.choose(d.at(.@"or"), try u.bitOp(x, y, .@"or"), z);
        z = try u.choose(d.at(.shl), try u.barrel(x, y, true), z);
        z = try u.choose(d.at(.shr), try u.barrel(x, y, false), z);
        z = try u.choose(d.at(.less), try u.flagWord(try b.lt(x, y, u.zero)), z);
        const jump = try u.both(d.at(.branch_zero), try u.allZero(x));
        const next = try u.choose(jump, arg, try u.add(pc, c.incr, false));
        return .{ .pc = next, .active = try u.both(active, try u.inv(d.at(.accept))), .acc = z };
    }

    /// A read starts at zero on each new address. Enforce the
    /// previous write on every later visit, and zero on inactive rows.
    fn finish(c: *Cpu, l: sort.Layout) !void {
        const u = c.u;
        const b = u.b;
        const input = try b.a.alloc(u1, c.raw.len);
        for (c.raw, input) |wire, *v| v.* = b.value(wire);
        var q = try sort.Trace.issue(b.a, l.shape, input, b.cap.incidences);
        defer q.deinit();
        const ordered = try sort.circuit(b, l.shape, c.raw, q.addresses);
        const w = u.bits;
        var addr = c.zeroes;
        var data = c.zeroes;
        for (0..l.shape.count) |i| {
            const row = ordered[i * l.raw ..][0..l.raw];
            const here = row[1..][0..w];
            const same = try u.both(try u.inv(row[0]), try u.eq(here, addr));
            const expected = try u.mask(same, data);
            for (row[3 + 2 * w ..][0..w], expected) |v, k| try b.equal(v, k);
            data = row[3 + 3 * w ..][0..w];
            addr = here;
        }
    }
};

/// Allocate the same fixed slots for either sorting network.
fn records(b: *net.Builder, m: Machine, guesses: []const u128, trace: ram.Trace, image: []const u128, stride: usize, count: usize) !Cpu {
    const u = try Logic.init(b, m.bits);
    var c = Cpu{ .u = u, .stride = stride, .reads = trace.accesses, .raw = try b.a.alloc(usize, count), .capacity = try u.constWord(m.capacity), .stop = try u.constWord(m.code.len), .base = try u.constWord(2 * m.code.len), .zeroes = try u.constWord(0), .incr = try u.constWord(1) };
    for (image, 0..) |word, i| {
        const value = try u.open(word);
        if (i < 2 * m.code.len and i % 2 == 0) _ = try Decode.init(u, value);
        const index = try u.constWord(i);
        try c.write(u.zero, index, u.zero, index, u.one, c.zeroes, value);
    }
    var state = State{ .active = u.one, .pc = c.zeroes, .acc = c.zeroes };
    for (guesses) |v| state = try c.step(state, v);
    try b.fix(state.active, 0);
    if (c.n != c.raw.len or c.head != c.reads.len) return error.InvalidTrace;
    return c;
}

/// Count the delayed calls before constructing the Boolean circuit.
/// Every public time step contributes four slots, including after halt.
pub fn delayedLayout(a: A, m: Machine, tag: rtl.Tag, pack: usize) !delayed.Layout {
    const image = try m.image(a);
    defer a.free(image);
    const w: usize = m.bits;
    const s = delayed.Shape{
        .count = try math.add(usize, image.len, try math.mul(usize, 4, m.steps)),
        .key = 2 + 2 * w,
        .payload = 1 + 2 * w,
        .tag = tag,
        .pack = pack,
    };
    return s.layout();
}

/// A gap is not a memory transaction. Carry the previous address
/// and last value across arbitrarily many gaps, without branching on
/// their physical positions when constructing the circuit.
fn scan(c: Cpu, rows: []const Word) !void {
    const u = c.u;
    const w = u.bits;
    var addr = c.zeroes;
    var data = c.zeroes;
    for (rows) |packed_row| {
        const row = packed_row[1..];
        const here = row[1..][0..w];
        const live = try u.inv(try u.either(packed_row[0], row[0]));
        const same = try u.both(live, try u.eq(here, addr));
        const expected = try u.mask(same, data);
        for (row[3 + 2 * w ..][0..w], expected) |v, k| try u.b.equal(v, k);
        data = try u.choose(live, row[3 + 3 * w ..][0..w], data);
        addr = try u.choose(live, here, addr);
    }
}

/// Section 13 signed CPU with packet sorting, reverse permutations
/// for inserting gaps and a scan over the entire public output length.
pub fn compileDelayed(a: A, m: Machine, guesses: []const u128, trace: ram.Trace, tag: rtl.Tag, pack: usize, cap: net.Budget) !net.Net {
    return (try inspectDelayed(a, m, guesses, trace, tag, pack, cap)).network;
}

pub const Record = struct {
    gap: bool,
    inactive: bool,
    address: u128,
    prior: u128,
    written: u128,
};

/// Wires for the actual sorted rows, before the memory scan. All
/// views are owned by network and remain valid until deinit.
pub const Delayed = struct {
    network: net.Net,
    layout: delayed.Layout,
    bits: u8,
    rows: []const Word,

    pub fn deinit(d: *Delayed) void {
        d.network.deinit();
        d.* = undefined;
    }

    fn read(d: Delayed, ids: Word) !u128 {
        var value: u128 = 0;
        for (ids) |i| {
            if (i >= d.network.path.len) return error.InvalidIndex;
            value = (value << 1) | d.network.path[i];
        }
        return value;
    }

    /// Read the circuit assignment without trusting the sorter's witness.
    pub fn record(d: Delayed, index: usize) !Record {
        if (index >= d.rows.len) return error.InvalidIndex;
        const ids = d.rows[index];
        const w: usize = d.bits;
        if (w == 0 or w > 128 or ids.len != 4 + 4 * w) return error.InvalidShape;
        return .{
            .gap = try d.read(ids[0..1]) == 1,
            .inactive = try d.read(ids[1..2]) == 1,
            .address = try d.read(ids[2..][0..w]),
            .prior = try d.read(ids[4 + 2 * w ..][0..w]),
            .written = try d.read(ids[4 + 3 * w ..][0..w]),
        };
    }
};

pub fn inspectDelayed(a: A, m: Machine, guesses: []const u128, trace: ram.Trace, tag: rtl.Tag, pack: usize, cap: net.Budget) !Delayed {
    const l = try delayedLayout(a, m, tag, pack);
    if (l.incidences > cap.incidences) return error.CircuitLimit;
    if (l.io_bits > cap.wires) return error.WireLimit;
    if (!try m.checkProcessor(a, guesses, trace)) return error.InvalidTrace;
    const image = try m.image(a);
    defer a.free(image);
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    var b = net.Builder{ .cap = cap, .a = arena.allocator() };
    const c = try records(&b, m, guesses, trace, image, l.raw, l.io_bits);
    const input = try a.alloc(u1, c.raw.len);
    defer a.free(input);
    for (c.raw, input) |wire, *v| v.* = b.value(wire);
    var q = try delayed.Trace.issue(a, l.shape, input, cap.incidences);
    defer q.deinit();
    const ordered = try packed_sort.circuit(&b, l.shape, c.raw, q.addresses);
    try scan(c, ordered);
    const result = b.close(arena);
    if (result.incidences != l.incidences or result.block.calls.len != l.local_calls + l.lifted_calls) return error.InvalidAccounting;
    if (try result.weight(a, result.path) != trace.sign) return error.InvalidAssignment;
    return .{ .network = result, .layout = l, .bits = m.bits, .rows = ordered };
}

/// Produce one witness for a circuit whose topology depends only on
/// (word width, code length, input length, capacity, steps and tag).
/// The code words precede the data words in big-endian pin order.
/// Only guess instructions create independent computation choices.
pub fn compile(a: A, m: Machine, guesses: []const u128, trace: ram.Trace, tag: rtl.Tag, cap: net.Budget) !net.Net {
    const plan = try tagRam.Plan.init(a, m, tag, cap.incidences);
    const shape_cost = try Size.count(a, m, tag);
    if (shape_cost.gates > cap.gates) return error.GateLimit;
    if (shape_cost.pins > cap.wires) return error.WireLimit;
    if (!try m.checkProcessor(a, guesses, trace)) return error.InvalidTrace;
    const image = try m.image(a);
    defer a.free(image);
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    var b = net.Builder{ .cap = cap, .a = arena.allocator() };
    var c = try records(&b, m, guesses, trace, image, plan.layout.raw, plan.layout.io_bits);
    try c.finish(plan.layout);
    const result = b.close(arena);
    if (result.incidences != try plan.layout.incidences() or result.block.calls.len != plan.layout.calls) return error.InvalidAccounting;
    try shape_cost.check(result);
    if (try result.weight(a, result.path) != trace.sign) return error.InvalidAssignment;
    return result;
}

const test_cap = net.Budget{ .gates = 2_000_000, .wires = 5_000_000, .incidences = 2_000_000 };
const short = rtl.Tag{ .height = 5, .width = 6 };
const selected = Machine{ .bits = 6, .capacity = 4, .input = &.{ 2, 5 }, .steps = 8, .code = &.{
    .{ .op = .guess },                 .{ .op = .store, .arg = 0, .indirect = true }, .{ .op = .less, .arg = 1 },
    .{ .op = .branch_zero, .arg = 7 }, .{ .op = .load, .arg = 2 },                    .{ .op = .sign },
    .{ .op = .accept },                .{ .op = .reject },
} };

test "signed RAM compiler uses the same hardware across programs, inputs and guesses" {
    const a = t.allocator;
    const slots = [_]u128{ 3, 0, 0, 0, 0, 0, 0, 0 };
    var r = (try selected.execute(a, &slots)).?;
    defer r.deinit();
    var n = try compile(a, selected, &slots, r, short, test_cap);
    defer n.deinit();
    try t.expectEqual(-1, try n.weight(a, n.path));
    var m = selected;
    m.code = &.{ .{ .op = .load, .arg = 0 }, .{ .op = .xor, .arg = 1 }, .{ .op = .add, .arg = 0 }, .{ .op = .sub, .arg = 1 }, .{ .op = .shl, .arg = 1 }, .{ .op = .sign }, .{ .op = .accept }, .{ .op = .reject } };
    m.input = &.{ 1, 6 };
    const zeros = [_]u128{0} ** 8;
    var changed = (try m.execute(a, &zeros)).?;
    defer changed.deinit();
    var other = try compile(a, m, &zeros, changed, short, test_cap);
    defer other.deinit();
    try t.expectEqual(1, try n.weight(a, other.path));
    try t.expectEqualSlices(@import("program.zig").Gate, n.block.hardware.gates, other.block.hardware.gates);
    try t.expectEqualSlices(usize, n.block.hardware.pins, other.block.hardware.pins);
    for (n.block.calls, other.block.calls) |x, y| {
        try t.expectEqualSlices(usize, x.input, y.input);
        try t.expectEqualSlices(usize, x.output, y.output);
        try t.expectEqualSlices(usize, x.addresses, y.addresses);
    }
    const out = try n.pins(a);
    defer a.free(out);
    const img = try selected.image(a);
    defer a.free(img);
    for (img, 0..) |v, i| {
        var word: u128 = 0;
        for (out[6 * i ..][0..6]) |bit| word = 2 * word + bit;
        try t.expectEqual(v, word);
    }
}

test "chronological processor accepts a stale read but the compiled physical circuit rejects it" {
    const a = t.allocator;
    const m = Machine{ .bits = 6, .capacity = 2, .steps = 4, .input = &.{1}, .code = &.{ .{ .op = .load }, .{ .op = .sign }, .{ .op = .accept } } };
    const guesses = [_]u128{ 0, 0, 0, 0 };
    var r = (try m.execute(a, &guesses)).?;
    defer r.deinit();
    r.accesses[2].before = 0;
    r.accesses[2].after = 0;
    r.sign = 1;
    try t.expect(try m.checkProcessor(a, &guesses, r));
    try t.expectError(error.InvalidAssignment, compile(a, m, &guesses, r, short, test_cap));
}

/// Counts are computed from word width, fixed instruction and input
/// lengths, and the column schedule before a witness is chosen.
pub const Size = struct {
    steps: usize,
    program: usize,
    input: usize,
    word_bits: usize,
    shifts: usize,
    decode: u128,
    step: u128,
    ordering: u128,
    adjacency: u128,
    gates: u128,
    incidences: u128,
    pins: u128,
    max_wires: u128,

    pub fn count(a: A, m: Machine, tag: rtl.Tag) !Size {
        const p = try tagRam.Plan.init(a, m, tag, math.maxInt(usize));
        const l = p.layout;
        const b: u128 = m.bits;
        const g: u128 = tag.height;
        const w: u128 = tag.width;
        const k: u128 = math.log2_int_ceil(usize, m.bits);
        const decoder = 2 * (b - 5) + 16 * (6 * 4 + 3) + 8 * 3 + 8;
        const add = 15 * b - 9;
        const guess = 3 * b + 14;
        const access = guess + 9 * b + 6 * b + 3;
        const barrel = 9 * b * k + 3 * (b - k) + 3 + 3 * b;
        const step = 7 * add + 4 * access + decoder + guess + 2 * barrel + 180 * b + 46;
        const n: u128 = l.plan.base;
        const fields: u128 = l.fields;
        const stride: u128 = l.stride;
        const pad = fields * w - stride;
        const key: u128 = 1 + l.shape.key + l.index_bits;
        const sort_gates = 2 + 2 * @as(u128, l.plan.padded) + l.plan.stats.calls *
            (n * (fields * (w + g) + 2 * pad) + (n - 1) * (12 * key + 2));
        const adjacent = l.shape.count * (12 * b + 9);
        const gates = 4 + decoder * m.code.len + step * m.steps + sort_gates + adjacent;
        const pins = b * p.initialized;
        // Each table emits at most two new wires. Independent
        // allocations are the pins, guessed reads and words, addresses
        // and returned data of the exact permutations.
        const wires = 2 * gates + pins + 5 * b * m.steps + l.volume + l.address_bits;
        return .{ .steps = m.steps, .program = m.code.len, .input = m.input.len, .word_bits = m.bits, .shifts = @intCast(k), .decode = decoder, .step = step, .ordering = sort_gates, .adjacency = adjacent, .gates = gates, .incidences = try l.incidences(), .pins = pins, .max_wires = wires };
    }
    pub fn check(s: Size, n: net.Net) !void {
        if (s.gates != n.block.hardware.gates.len or s.incidences != n.incidences or s.pins != n.block.hardware.pins.len or
            s.max_wires < n.path.len) return error.InvalidAccounting;
    }
};

pub const Shape = struct {
    bits: u8,
    code: usize,
    data: usize,
    capacity: usize,
    steps: usize,

    pub fn of(m: Machine) Shape {
        return .{ .bits = m.bits, .code = m.code.len, .data = m.input.len, .capacity = m.capacity, .steps = m.steps };
    }
    /// Build the verifier without an accepting execution or any program.
    /// The returned sample path uses a zero image and halts at step one.
    /// All code and input words remain open tensor indices.
    pub fn hardware(s: Shape, a: A, tag: rtl.Tag, cap: net.Budget) !net.Net {
        return s.build(a, tag, null, cap);
    }
    pub fn hardwareDelayed(s: Shape, a: A, tag: rtl.Tag, pack: usize, cap: net.Budget) !net.Net {
        return s.build(a, tag, pack, cap);
    }
    fn build(s: Shape, a: A, tag: rtl.Tag, pack: ?usize, cap: net.Budget) !net.Net {
        if (s.code == 0 or s.steps == 0 or s.data > s.capacity or s.bits < 5 or s.bits > 128) return error.InvalidMachine;
        const len = try math.add(usize, try math.mul(usize, s.code, 2), s.capacity);
        const max = @as(u128, math.maxInt(u128)) >> @intCast(128 - s.bits);
        if (len - 1 > max or @as(u128, 4) * s.steps - 1 > max) return error.WordTooSmall;
        if (@as(u128, s.bits) * (2 * s.code + s.data) > cap.wires or s.steps > cap.gates) return error.CircuitLimit;
        const code = try a.alloc(ram.Instruction, s.code);
        defer a.free(code);
        @memset(code, .{ .op = .accept });
        const data = try a.alloc(u128, s.data);
        defer a.free(data);
        @memset(data, 0);
        const m = Machine{ .bits = s.bits, .capacity = s.capacity, .steps = s.steps, .input = data, .code = code };
        const zeros = try a.alloc(u128, s.steps);
        defer a.free(zeros);
        @memset(zeros, 0);
        var rows = [_]rtl.Access{ .{ .address = 0, .time = 0, .before = 0, .after = 0, .write = false }, .{ .address = 1, .time = 1, .before = 0, .after = 0, .write = false } };
        const r = ram.Trace{ .allocator = a, .sign = 1, .steps = 1, .accesses = &rows };
        if (pack) |k| return compileDelayed(a, m, zeros, r, tag, k, cap);
        return compile(a, m, zeros, r, tag, cap);
    }
};

test "a single shape builds hardware before the program is known" {
    const a = t.allocator;
    const shape = Shape.of(selected);
    var n = try shape.hardware(a, short, test_cap);
    defer n.deinit();
    const size = try Size.count(a, selected, short);
    try t.expectEqual(size.gates, n.block.hardware.gates.len);
    try size.check(n);
    const guesses = [_]u128{ 1, 0, 0, 0, 0, 0, 0, 0 };
    var r = (try selected.execute(a, &guesses)).?;
    defer r.deinit();
    var actual = try compile(a, selected, &guesses, r, short, test_cap);
    defer actual.deinit();
    try size.check(actual);
    try t.expectEqual(-1, try n.weight(a, actual.path));
}

test "direct stores, read through a pointer, and a taken jump agree with the circuit" {
    const a = t.allocator;
    const m = Machine{ .bits = 8, .capacity = 8, .steps = 15, .input = &.{ 3, 1, 2, 0 }, .code = &.{
        .{ .op = .constant, .arg = 255 },             .{ .op = .add, .arg = 1 },   .{ .op = .branch_zero, .arg = 4 }, .{ .op = .reject },
        .{ .op = .constant, .arg = 64 },              .{ .op = .@"or", .arg = 0 }, .{ .op = .@"and", .arg = 0 },      .{ .op = .store, .arg = 3 },
        .{ .op = .load, .arg = 0, .indirect = true }, .{ .op = .shr, .arg = 1 },   .{ .op = .sign },                  .{ .op = .shl, .arg = 8 },
        .{ .op = .sign },                             .{ .op = .accept },
    } };
    const gs = [_]u128{0} ** 15;
    var r = (try m.execute(a, &gs)).?;
    defer r.deinit();
    const tag = rtl.Tag{ .height = 7, .width = 9 };
    var n = try compile(a, m, &gs, r, tag, test_cap);
    defer n.deinit();
    try t.expectEqual(-1, try n.weight(a, n.path));
    try (try Size.count(a, m, tag)).check(n);
    const j = n.block.hardware.pins[0];
    n.path[j] ^= 1;
    try t.expectEqual(0, try n.weight(a, n.path));
}

test "verification uses the prefix of a large zero-initialized address space" {
    if (@bitSizeOf(usize) < 64) return error.SkipZigTest;
    const a = t.allocator;
    const m = Machine{ .bits = 64, .capacity = 1 << 52, .steps = 1, .input = &.{}, .code = &.{.{ .op = .accept }} };
    var rows = [_]rtl.Access{
        .{ .address = 0, .time = 0, .before = 0, .after = 0, .write = false }, .{ .address = 1, .time = 1, .before = 0, .after = 0, .write = false },
    };
    const claimed = ram.Trace{ .allocator = a, .steps = 1, .sign = 1, .accesses = &rows };
    try t.expect(try m.verify(a, &.{0}, claimed));
    const p = try tagRam.Plan.init(a, m, short, test_cap.incidences);
    try t.expectEqual(2, p.initialized);
}

test "delayed memory scan carries writes across gaps and checks the signed assignment" {
    const a = t.allocator;
    const m = Machine{ .bits = 5, .capacity = 1, .steps = 4, .input = &.{3}, .code = &.{
        .{ .op = .load, .arg = 0 }, .{ .op = .sign }, .{ .op = .accept },
    } };
    const z = [_]u128{0} ** 4;
    const tag = rtl.Tag{ .height = 6, .width = 64 };
    const l = try delayedLayout(a, m, tag, 2);
    try t.expect(l.final > l.shape.count);
    var tr = (try m.execute(a, &z)).?;
    defer tr.deinit();
    var cap = test_cap;
    cap.incidences = l.incidences - 1;
    try t.expectError(error.CircuitLimit, compileDelayed(a, m, &z, tr, tag, 2, cap));
    cap.incidences += 1;
    var n = try compileDelayed(a, m, &z, tr, tag, 2, cap);
    defer n.deinit();
    try t.expectEqual(-1, try n.weight(a, n.path));
    try t.expectEqual(l.incidences, n.incidences);
    var blank = try Shape.of(m).hardwareDelayed(a, tag, 2, cap);
    defer blank.deinit();
    try t.expectEqualSlices(@import("program.zig").Gate, blank.block.hardware.gates, n.block.hardware.gates);
    try t.expectEqual(-1, try blank.weight(a, n.path));
    const wire = n.block.calls[0].addresses[0];
    n.path[wire] ^= 1;
    try t.expectEqual(0, try blank.weight(a, n.path));
    n.path[wire] ^= 1;
    // This alternative read preserves the low sign bit. It passes
    // processor replay and contradicts the initialized memory.
    const x = &tr.accesses[2];
    x.before = 1;
    x.after = 1;
    try t.expect(try m.checkProcessor(a, &z, tr));
    try t.expectError(error.InvalidAssignment, compileDelayed(a, m, &z, tr, tag, 2, cap));
}
