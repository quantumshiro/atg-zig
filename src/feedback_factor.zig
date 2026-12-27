//! Fixed signed RAM kernel for a worker's local truth tables.
//! A table has at most three binary inputs. The same program checks
//! identity pins, copies, zeros and signed trivalent terms.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const ram = @import("ram.zig");
const pg = @import("program.zig");

pub const Ref = union(enum) {
    zero,
    rail: usize,
    shared: usize,
    private: usize,
};

pub const Input = struct {
    /// Local rail pairs, each ordered negative end then positive end.
    rail: []const u1,
    shared: []const u1,
    /// Private cells of a checked local side receipt.
    private: []const u1 = &.{},

    fn index(x: Input, r: Ref) !usize {
        const left = @as(usize, 7);
        const middle = try math.add(usize, left, x.rail.len);
        const right = try math.add(usize, middle, x.shared.len);
        return switch (r) {
            .zero => 5,
            .rail => |i| if (i < x.rail.len) left + i else error.InvalidRail,
            .shared => |i| if (i < x.shared.len) middle + i else error.InvalidPin,
            .private => |i| if (i < x.private.len) try math.add(usize, right, i) else error.InvalidReceipt,
        };
    }

    pub fn value(x: Input, r: Ref) !u1 {
        _ = try x.index(r);
        return switch (r) {
            .zero => 0,
            .rail => |i| x.rail[i],
            .shared => |i| x.shared[i],
            .private => |i| x.private[i],
        };
    }
};

pub const Check = struct {
    fields: [3]Ref,
    table: [8]i8,

    pub fn init(fields: []const Ref, data: []const i8) !Check {
        if (fields.len > 3 or data.len != @as(usize, 1) << @intCast(fields.len)) return error.InvalidGate;
        var c = Check{ .fields = @splat(.zero), .table = @splat(0) };
        @memcpy(c.fields[3 - fields.len ..], fields);
        @memcpy(c.table[0..data.len], data);
        for (data) |v| if (v < -1 or v > 1) return error.InvalidGate;
        return c;
    }

    pub fn gate(g: pg.Gate, fields: []const Ref) !Check {
        if (g.arity != fields.len) return error.InvalidGate;
        return init(fields, g.data[0 .. @as(usize, 1) << g.arity]);
    }

    pub fn equal(a: Ref, b: Ref) Check {
        return init(&.{ a, b }, &.{ 1, 0, 0, 1 }) catch unreachable;
    }

    pub fn answer(c: Check, x: Input) !i8 {
        var k: usize = 0;
        for (c.fields) |r| k = k * 2 + try x.value(r);
        for (c.table) |v| if (v < -1 or v > 1) return error.InvalidGate;
        return c.table[k];
    }
};

pub fn product(checks: []const Check, input: Input) !i8 {
    var sign: i8 = 1;
    for (checks) |s| sign *= try s.answer(input);
    return sign;
}

// Data cells 0–6 hold the next instruction address, remaining count,
// one, an indirect address, table index, zero, and the table length.
pub const code = [_]ram.Instruction{
    .{ .op = .load, .arg = 1 },                   .{ .op = .branch_zero, .arg = 40 },
    .{ .op = .load, .arg = 0, .indirect = true }, .{ .op = .store, .arg = 3 },
    .{ .op = .load, .arg = 3, .indirect = true }, .{ .op = .shl, .arg = 2 },
    .{ .op = .store, .arg = 4 },                  .{ .op = .load, .arg = 0 },
    .{ .op = .add, .arg = 2 },                    .{ .op = .store, .arg = 0 },
    .{ .op = .load, .arg = 0, .indirect = true }, .{ .op = .store, .arg = 3 },
    .{ .op = .load, .arg = 3, .indirect = true }, .{ .op = .shl, .arg = 1 },
    .{ .op = .add, .arg = 4 },                    .{ .op = .store, .arg = 4 },
    .{ .op = .load, .arg = 0 },                   .{ .op = .add, .arg = 2 },
    .{ .op = .store, .arg = 0 },                  .{ .op = .load, .arg = 0, .indirect = true },
    .{ .op = .store, .arg = 3 },                  .{ .op = .load, .arg = 3, .indirect = true },
    .{ .op = .add, .arg = 4 },                    .{ .op = .store, .arg = 4 },
    .{ .op = .load, .arg = 0 },                   .{ .op = .add, .arg = 2 },
    .{ .op = .store, .arg = 0 },                  .{ .op = .add, .arg = 4 },
    .{ .op = .store, .arg = 3 },                  .{ .op = .load, .arg = 3, .indirect = true },
    .{ .op = .branch_zero, .arg = 41 },           .{ .op = .sign },
    .{ .op = .load, .arg = 0 },                   .{ .op = .add, .arg = 6 },
    .{ .op = .store, .arg = 0 },                  .{ .op = .load, .arg = 1 },
    .{ .op = .sub, .arg = 2 },                    .{ .op = .store, .arg = 1 },
    .{ .op = .constant },                         .{ .op = .branch_zero, .arg = 0 },
    .{ .op = .accept },                           .{ .op = .reject },
};

pub const Limits = struct {
    steps: usize = 10_000_000,
    words: usize = 10_000_000,
    bits: u8 = 64,
};

pub const Work = struct {
    steps: usize,
    words: usize,

    pub fn measure(n: usize, rails: usize, shared: usize, additional: usize) !Work {
        const base = try math.add(usize, 7, try math.add(usize, rails, try math.add(usize, shared, additional)));
        return .{ .steps = try math.add(usize, 3, try math.mul(usize, 40, n)), .words = try math.add(usize, base, try math.mul(usize, 11, n)) };
    }
};

/// One accepted trace with the product sign, or zero on rejection.
/// The deterministic input path is checked by the signed RAM verifier.
pub fn execute(a: A, checks: []const Check, x: Input, b: Limits) !i8 {
    const work = try Work.measure(checks.len, x.rail.len, x.shared.len, x.private.len);
    if (work.steps > b.steps or work.words > b.words) return error.WorkerLimit;
    const expected = try product(checks, x);
    const input = try a.alloc(u128, work.words);
    defer a.free(input);
    const start = work.words - 11 * checks.len;
    input[0..7].* = .{ start, checks.len, 1, 0, 0, 0, 8 };
    var k: usize = 7;
    for ([_][]const u1{ x.rail, x.shared, x.private }) |v| {
        for (v, input[k..][0..v.len]) |bit, *slot| slot.* = bit;
        k += v.len;
    }
    for (checks) |s| {
        for (s.fields, input[k..][0..3]) |r, *v| v.* = try x.index(r);
        for (s.table, input[k + 3 ..][0..8]) |z, *v| v.* = switch (z) {
            -1 => 1,
            0 => 0,
            1 => 2,
            else => return error.InvalidGate,
        };
        k += 11;
    }
    const device = ram.Machine{ .bits = b.bits, .steps = work.steps, .capacity = input.len, .code = &code, .input = input };
    const guesses = try a.alloc(u128, work.steps);
    defer a.free(guesses);
    @memset(guesses, 0);
    if (try device.execute(a, guesses)) |trace| {
        var result = trace;
        defer result.deinit();
        if (result.sign != expected or !try device.verify(a, guesses, result)) return error.InvalidTrace;
        return result.sign;
    }
    if (expected != 0) return error.InvalidTrace;
    return 0;
}

test "one signed interpreter handles equality, sign, scalar and three-leg gates" {
    const t = std.testing;
    const a = t.allocator;
    const checks = [_]Check{
        .equal(.{ .rail = 0 }, .{ .rail = 1 }),
        try .gate(.sign(0), &.{.{ .shared = 0 }}),
        try .gate(.binary(0, 1, 2, .xor), &.{ .{ .shared = 0 }, .{ .rail = 0 }, .{ .private = 0 } }),
        try .init(&.{}, &.{-1}),
    };
    for (0..16) |i| {
        const x: Input = .{ .rail = &.{ @truncate(i), @truncate(i >> 1) }, .shared = &.{@truncate(i >> 2)}, .private = &.{@truncate(i >> 3)} };
        try t.expectEqual(try product(&checks, x), try execute(a, &checks, x, .{}));
    }
    const empty = Input{ .rail = &.{}, .shared = &.{} };
    try t.expectEqual(1, try execute(a, &.{}, empty, .{}));
    try t.expectError(error.InvalidRail, execute(a, &checks, empty, .{}));
    try t.expectError(error.WorkerLimit, execute(a, &.{}, empty, .{ .steps = 2 }));
}
