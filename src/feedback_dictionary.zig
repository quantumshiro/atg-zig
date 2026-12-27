//! One signed lookup image shared by all workers. Table numbers use
//! row zero as the least significant ternary digit. Binary input pins
//! are ordered most significant first.
const std = @import("std");
const factor = @import("feedback_factor.zig");
const A = std.mem.Allocator;

pub const classes = 6561;
pub const size = classes * 8 * 2;

pub fn number(table: [8]i8) !usize {
    var n: usize = 0;
    for (0..8) |k| {
        const digit: usize = switch (table[7 - k]) {
            0 => 0,
            1 => 1,
            -1 => 2,
            else => return error.InvalidGate,
        };
        n = 3 * n + digit;
    }
    return n;
}

fn pair(digit: usize) [2]u1 {
    return .{ @intFromBool(digit != 0), @intFromBool(digit == 2) };
}

pub const Image = struct {
    allocator: A,
    code: []u1,

    pub fn init(a: A, bit_cap: usize) !Image {
        if (bit_cap < size) return error.ProgramTooLong;
        const bits = try a.alloc(u1, size);
        for (0..classes) |id| {
            var n = id;
            for (0..8) |k| {
                bits[2 * (8 * id + k) ..][0..2].* = pair(n % 3);
                n /= 3;
            }
        }
        return .{ .allocator = a, .code = bits };
    }
    pub fn deinit(im: *Image) void {
        im.allocator.free(im.code);
        im.* = undefined;
    }
    pub fn self(im: Image, ops: []const factor.Check, rail: []const u1, shared: []const u1) !i8 {
        try verify(im.code);
        return run(im.code, ops, .{ .rail = rail, .shared = shared, .private = im.code });
    }
};

pub fn verify(code: []const u1) !void {
    if (code.len != size) return error.InvalidDictionary;
    for (0..classes) |id| {
        var v: usize = 0;
        for (0..8) |j| {
            const i = 2 * (8 * id + 7 - j);
            if (code[i] == 0 and code[i + 1] != 0) return error.InvalidDictionary;
            v = 3 * v + @as(usize, code[i]) + code[i + 1];
        }
        if (v != id) return error.InvalidDictionary;
    }
}

/// Evaluate with the supplied ROM. Validate once with verify before
/// reusing an immutable image across many invocations.
pub fn run(code: []const u1, ops: []const factor.Check, x: factor.Input) !i8 {
    if (code.len != size) return error.InvalidDictionary;
    var acc: i8 = 1;
    for (ops) |op| {
        var row: usize = 0;
        for (op.fields) |r| row = row * 2 + try x.value(r);
        const addr = 2 * (8 * try number(op.table) + row);
        if (code[addr] == 0) acc = 0 else if (code[addr + 1] == 1) acc = -acc;
    }
    return acc;
}

test "dictionary decodes every signed table, rejects corrupt images and reads itself" {
    const t = std.testing;
    try t.expectError(error.ProgramTooLong, Image.init(t.allocator, size - 1));
    var im = try Image.init(t.allocator, size);
    defer im.deinit();
    try verify(im.code);
    var c = factor.Check{ .fields = .{ .{ .rail = 0 }, .{ .rail = 1 }, .{ .rail = 2 } }, .table = @splat(0) };
    for (0..classes) |id| {
        try t.expectEqual(id, try number(c.table));
        for (0..8) |k| {
            const pins = [_]u1{ @truncate(k >> 2), @truncate(k >> 1), @truncate(k) };
            try t.expectEqual(c.table[k], try run(im.code, &.{c}, .{ .rail = &pins, .shared = &.{} }));
        }
        for (&c.table) |*v| {
            v.* = switch (v.*) {
                0 => 1,
                1 => -1,
                else => 0,
            };
            if (v.* != 0) break;
        }
    }
    const op = try factor.Check.init(&.{.{ .private = size - 1 }}, &.{ 1, -1 });
    try t.expectEqual(-1, try im.self(&.{op}, &.{}, &.{}));
    im.code[size - 1] ^= 1;
    try t.expectError(error.InvalidDictionary, verify(im.code));
    try t.expectError(error.InvalidDictionary, verify(im.code[1..]));
}

test "dictionary product has no machine word limit on the number of pins" {
    var im = try Image.init(std.testing.allocator, size);
    defer im.deinit();
    var ops: [129]factor.Check = undefined;
    for (&ops, 0..) |*op, i| op.* = try .init(&.{.{ .shared = i }}, &.{ 0, -1 });
    const input = factor.Input{ .rail = &.{}, .shared = &(@as([129]u1, @splat(1))) };
    try std.testing.expectEqual(-1, try run(im.code, &ops, input));
    ops[0].table[1] = 0;
    ops[128].fields[2] = .{ .shared = 129 };
    try std.testing.expectError(error.InvalidPin, run(im.code, &ops, input));
}
