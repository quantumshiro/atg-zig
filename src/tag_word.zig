//! Fixed-width word operations expanded into binary trivalent tables.
//! Wires are big endian. All addition and subtraction wrap at the width.
const std = @import("std");
const net = @import("tag_net.zig");
const t = std.testing;
pub const Word = []const usize;
pub const Logic = struct {
    b: *net.Builder,
    bits: usize,
    zero: usize,
    one: usize,

    pub fn init(b: *net.Builder, bits: usize) !Logic {
        if (bits == 0 or bits > 128) return error.InvalidWidth;
        return .{ .b = b, .bits = bits, .zero = try b.constant(0), .one = try b.constant(1) };
    }
    fn alloc(u: Logic) ![]usize {
        return u.b.a.alloc(usize, u.bits);
    }

    pub fn open(u: Logic, v: u128) !Word {
        const out = try u.alloc();
        for (out, 0..) |*wire, i| wire.* = try u.b.open(@truncate(v >> @intCast(u.bits - 1 - i)));
        return out;
    }
    pub fn constWord(u: Logic, v: u128) !Word {
        const out = try u.alloc();
        for (out, 0..) |*wire, i| wire.* = if ((v >> @intCast(u.bits - 1 - i)) & 1 == 0) u.zero else u.one;
        return out;
    }
    pub fn flagWord(u: Logic, flag: usize) !Word {
        const out = try u.alloc();
        @memset(out, u.zero);
        out[u.bits - 1] = flag;
        return out;
    }
    pub fn read(u: Logic, x: Word) u128 {
        var n: u128 = 0;
        for (x) |wire| n = (n << 1) | u.b.value(wire);
        return n;
    }
    pub fn inv(u: Logic, x: usize) !usize {
        return u.b.logic(u.one, x, .xor);
    }
    pub fn both(u: Logic, x: usize, y: usize) !usize {
        return u.b.logic(x, y, .@"and");
    }
    pub fn either(u: Logic, x: usize, y: usize) !usize {
        return u.b.logic(x, y, .@"or");
    }
    pub fn implies(u: Logic, p: usize, q: usize) !void {
        try u.b.fix(try u.both(p, try u.inv(q)), 0);
    }
    pub fn allZero(u: Logic, x: Word) !usize {
        var v = u.zero;
        for (x) |wire| v = try u.either(v, wire);
        return u.inv(v);
    }
    pub fn eq(u: Logic, x: Word, y: Word) !usize {
        if (x.len != y.len) return error.InvalidShape;
        var diff = u.zero;
        for (x, y) |a, b| diff = try u.either(diff, try u.b.logic(a, b, .xor));
        return u.inv(diff);
    }
    pub fn bitOp(u: Logic, x: Word, y: Word, comptime op: anytype) !Word {
        if (x.len != u.bits or y.len != u.bits) return error.InvalidShape;
        const out = try u.alloc();
        for (out, x, y) |*wire, a, b| wire.* = try u.b.logic(a, b, op);
        return out;
    }
    pub fn choose(u: Logic, p: usize, x: Word, y: Word) !Word {
        if (x.len != u.bits or y.len != u.bits) return error.InvalidShape;
        const out = try u.alloc();
        for (out, x, y) |*wire, a, b| wire.* = try u.b.select(p, a, b);
        return out;
    }
    pub fn mask(u: Logic, p: usize, x: Word) !Word {
        if (x.len != u.bits) return error.InvalidShape;
        const out = try u.alloc();
        for (out, x) |*wire, i| wire.* = try u.both(p, i);
        return out;
    }
    pub fn guess(u: Logic, v: u128, active: usize) !Word {
        const out = try u.alloc();
        for (out, 0..) |*wire, i| wire.* = try u.b.fresh(@truncate(v >> @intCast(u.bits - 1 - i)));
        try u.implies(try u.inv(active), try u.allZero(out));
        return out;
    }

    pub fn add(u: Logic, x: Word, y: Word, subtract: bool) !Word {
        if (x.len != u.bits or y.len != u.bits) return error.InvalidShape;
        const out = try u.alloc();
        var carry = if (subtract) u.one else u.zero;
        var i = u.bits;
        while (i != 0) {
            i -= 1;
            const v = if (subtract) try u.inv(y[i]) else y[i];
            const m = try u.b.logic(x[i], v, .xor);
            out[i] = try u.b.logic(m, carry, .xor);
            if (i != 0) carry = try u.either(try u.both(m, carry), try u.both(x[i], v));
        }
        return out;
    }

    /// A controlled shift for each low bit of the offset. An active
    /// higher bit shifts out the whole word, including at width 128.
    pub fn barrel(u: Logic, x: Word, y: Word, left: bool) !Word {
        if (x.len != u.bits or y.len != u.bits) return error.InvalidShape;
        var last = x;
        var i = u.bits;
        var d: usize = 1;
        while (d < u.bits) : (d *= 2) {
            i -= 1;
            const out = try u.alloc();
            for (out, 0..) |*wire, j| {
                const other = if (left) (if (j + d < u.bits) last[j + d] else u.zero) else if (j >= d) last[j - d] else u.zero;
                wire.* = try u.b.select(y[i], other, last[j]);
            }
            last = out;
        }
        return u.mask(try u.allZero(y[0..i]), last);
    }
};

test "wrap and variable offsets at odd and full widths" {
    for ([_]usize{ 1, 5, 6, 11, 64, 127, 128 }) |width| {
        const mask = @as(u128, std.math.maxInt(u128)) >> @as(u7, @intCast(128 - width));
        const v = mask & 0x8765432112345678fedcba9876543211;
        for ([_]u128{ 0, 1, width - 1, width, mask }) |amount| {
            var arena = std.heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            var b = net.Builder{ .a = arena.allocator(), .cap = .{ .gates = 200000, .wires = 500000, .incidences = 0 } };
            const u = try Logic.init(&b, width);
            const x = try u.open(v);
            const y = try u.open(amount);
            const w = amount & mask;
            try t.expectEqual((v +% w) & mask, u.read(try u.add(x, y, false)));
            try t.expectEqual((v -% w) & mask, u.read(try u.add(x, y, true)));
            try t.expectEqual(if (w >= width) @as(u128, 0) else (v << @intCast(w)) & mask, u.read(try u.barrel(x, y, true)));
            try t.expectEqual(if (w >= width) @as(u128, 0) else v >> @intCast(w), u.read(try u.barrel(x, y, false)));
            const n = b.close(arena);
            try t.expectEqual(1, try n.weight(t.allocator, n.path));
        }
    }
}
