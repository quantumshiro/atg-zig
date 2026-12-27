//! Signed local program for the §15 decoder. Only the referenced pins
//! enter the initial table, and all inessential coordinates are removed.
//! Each assignment occupies a presence bit followed by a sign bit.
const std = @import("std");
const factor = @import("feedback_factor.zig");
const A = std.mem.Allocator;
const Ref = factor.Ref;
const Check = factor.Check;
const t = std.testing;

pub const Limits = struct {
    rows: usize = 1 << 16,
    work: u128 = 1 << 24,
    bits: usize = 1 << 17,
};

const Row = struct { index: [3]?usize, data: [8]i8 };

fn bit(x: usize, n: usize, j: usize) usize {
    return (x >> @intCast(n - 1 - j)) & 1;
}

pub const Program = struct {
    allocator: A,
    pins: []const Ref,
    code: []const u1,
    visits: u128,

    pub fn deinit(p: *Program) void {
        p.allocator.free(p.pins);
        p.allocator.free(p.code);
        p.* = undefined;
    }

    pub fn compile(a: A, checks: []const Check, limits: Limits) !Program {
        if (checks.len > limits.work) return error.WorkerLimit;
        const rows = try a.alloc(Row, checks.len);
        defer a.free(rows);
        var args: std.ArrayList(Ref) = .empty;
        defer args.deinit(a);
        for (checks, rows) |c, *row| {
            for (c.table) |v| if (v < -1 or v > 1) return error.InvalidGate;
            row.data = c.table;
            for (c.fields, &row.index) |ref, *dst| {
                if (ref == .zero) {
                    dst.* = null;
                    continue;
                }
                for (args.items, 0..) |p, i| {
                    if (std.meta.eql(p, ref)) {
                        dst.* = i;
                        break;
                    }
                } else {
                    dst.* = args.items.len;
                    try args.append(a, ref);
                    if (args.items.len >= @bitSizeOf(usize)) return error.RowLimit;
                }
            }
        }
        const n = args.items.len;
        const size = @as(usize, 1) << @intCast(n);
        if (size > limits.rows) return error.RowLimit;
        const visits = (@as(u128, checks.len) + 2 * n + 1) * size;
        if (visits > limits.work) return error.WorkerLimit;
        const table = try a.alloc(i8, size);
        defer a.free(table);
        for (table, 0..) |*val, x| {
            val.* = 1;
            for (rows) |r| {
                var idx: usize = 0;
                for (r.index) |j| idx = 2 * idx + if (j) |k| bit(x, n, k) else 0;
                val.* *= r.data[idx];
            }
        }
        var mask: usize = 0;
        var used: std.ArrayList(Ref) = .empty;
        defer used.deinit(a);
        for (args.items, 0..) |ref, j| {
            const step = @as(usize, 1) << @intCast(n - 1 - j);
            for (table, 0..) |v, x| {
                if (table[x ^ step] != v) {
                    mask |= step;
                    try used.append(a, ref);
                    break;
                }
            }
        }
        const width = @as(usize, 1) << @intCast(used.items.len);
        if (width > limits.bits / 2) return error.ProgramTooLong;
        const code = try a.alloc(u1, width * 2);
        errdefer a.free(code);
        var cursor: usize = 0;
        for (table, 0..) |v, x| {
            if (x & ~mask != 0) continue;
            code[cursor] = @intFromBool(v != 0);
            code[cursor + 1] = @intFromBool(v < 0);
            cursor += 2;
        }
        // Check every preimage of each projected row, including zeros.
        for (table, 0..) |v, x| {
            var idx: usize = 0;
            for (0..n) |j| if (bit(mask, n, j) != 0) {
                idx = idx * 2 + bit(x, n, j);
            };
            if (try read(code, idx) != v) return error.InconsistentProjection;
        }
        return .{ .allocator = a, .pins = try used.toOwnedSlice(a), .code = code, .visits = visits };
    }

    fn read(code: []const u1, idx: usize) !i8 {
        if (idx >= code.len / 2) return error.InvalidProgram;
        if (code[idx * 2] == 0) return if (code[idx * 2 + 1] == 0) 0 else error.InvalidProgram;
        return if (code[idx * 2 + 1] == 1) -1 else 1;
    }

    pub fn run(p: Program, x: factor.Input) !i8 {
        if (p.pins.len >= @bitSizeOf(usize) - 1 or
            p.code.len != @as(usize, 2) << @intCast(p.pins.len)) return error.InvalidProgram;
        var idx: usize = 0;
        for (p.pins) |ref| idx = idx * 2 + try x.value(ref);
        return read(p.code, idx);
    }

    /// The read-only private input is the program itself.
    pub fn self(p: Program, rail: []const u1, shared: []const u1) !i8 {
        return p.run(.{ .rail = rail, .shared = shared, .private = p.code });
    }
};

test "projected local program reads its own sign and removes canceled fields" {
    const a = t.allocator;
    const toggle = try Check.init(&.{.{ .shared = 128 }}, &.{ 1, -1 });
    const parity = try Check.init(&.{ .{ .private = 1 }, .{ .rail = 0 } }, &.{ -1, 1, 1, -1 });
    const checks = [_]Check{ toggle, parity, toggle };
    var p = try Program.compile(a, &checks, .{});
    defer p.deinit();
    try t.expectEqual(2, p.pins.len);
    try t.expectEqualSlices(u1, &.{ 1, 1, 1, 0, 1, 0, 1, 1 }, p.code);
    var shared = [_]u1{0} ** 129;
    for ([_]u1{ 0, 1 }) |hidden| {
        shared[128] = hidden;
        for ([_]u1{ 0, 1 }) |r| {
            const x = factor.Input{ .rail = &.{r}, .shared = &shared, .private = p.code };
            try t.expectEqual(try factor.product(&checks, x), try p.self(&.{r}, &shared));
        }
    }
    try t.expectError(error.ProgramTooLong, Program.compile(a, &checks, .{ .bits = 7 }));
    try t.expectError(error.RowLimit, Program.compile(a, &checks, .{ .rows = 7 }));
    try t.expectError(error.WorkerLimit, Program.compile(a, &checks, .{ .work = p.visits - 1 }));
}
