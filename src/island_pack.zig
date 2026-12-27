//! Contiguous input transfers into packet workers in (11.3).
//! One source stream per type of bit. Each shared bit has two
//! destinations, including for self-loops. Order is little-endian.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const tasks = @import("tasks.zig");
const t = std.testing;

pub const Words = struct {
    len: usize,
    data: []u64,
    pub fn deinit(w: *Words, a: A) void {
        a.free(w.data);
        w.* = undefined;
    }
    fn blank(a: A, n: usize) !Words {
        const data = try a.alloc(u64, try math.divCeil(usize, n, 64));
        @memset(data, 0);
        return .{ .len = n, .data = data };
    }
    pub fn init(a: A, bits: []const u1) !Words {
        const w = try blank(a, bits.len);
        for (bits, 0..) |b, i| w.data[i / 64] |= @as(u64, b) << @as(u6, @truncate(i));
        return w;
    }
    fn check(w: Words, n: usize) !void {
        if (w.len != n or w.data.len != try math.divCeil(usize, n, 64)) return error.InvalidShape;
        const tail: u6 = @truncate(n);
        if (tail != 0 and w.data[w.data.len - 1] >> tail != 0) return error.NonzeroTail;
    }
    pub fn bit(w: Words, i: usize) !u1 {
        if (i >= w.len or i / 64 >= w.data.len) return error.InvalidIndex;
        return @truncate(w.data[i / 64] >> @as(u6, @truncate(i)));
    }
    fn cut(w: Words, start: usize, n: usize) u64 {
        const k: u6 = @truncate(start);
        const j = start / 64;
        var x = w.data[j] >> k;
        if (n + @as(usize, k) > 64) x |= w.data[j + 1] << (0 -% k);
        return x & (@as(u64, math.maxInt(u64)) >> @as(u6, @intCast(64 - n)));
    }
    fn send(w: Words, start: usize, x: u64, n: usize) void {
        const k: u6 = @truncate(start);
        const j = start / 64;
        w.data[j] |= x << k;
        if (n + @as(usize, k) > 64) w.data[j + 1] |= x >> (0 -% k);
    }
};

pub const Move = struct {
    task: usize,
    open: bool,
    source: usize,
    dest: usize,
    count: usize,

    fn contiguous(m: Move, task: usize, addr: tasks.Address, where: usize) bool {
        return task == m.task and addr.open == m.open and addr.index == m.source + m.count and where == m.dest + m.count;
    }
    fn run(m: Move, target: Words, src: Words) !void {
        if (m.count == 0 or m.dest > target.len or m.count > target.len - m.dest or m.source > src.len or m.count > src.len - m.source) return error.InvalidMove;
        var j: usize = 0;
        while (j < m.count) {
            const n = @min(m.count - j, 64);
            target.send(m.dest + j, src.cut(m.source + j, n), n);
            j += n;
        }
    }
};
pub const Map = struct {
    allocator: A,
    offsets: []usize,
    moves: []Move,
    pins: usize,
    shared: usize,
    total: usize,

    pub fn deinit(m: *Map) void {
        m.allocator.free(m.offsets);
        m.allocator.free(m.moves);
        m.* = undefined;
    }

    /// Borrow no plan data after compilation.
    pub fn compile(a: A, p: tasks.Plan) !Map {
        const offsets = try a.alloc(usize, p.tasks.len);
        errdefer a.free(offsets);
        const seen = try a.alloc(usize, p.tasks.len);
        defer a.free(seen);
        @memset(seen, 0);
        var sum: usize = 0;
        for (p.tasks, offsets) |q, *j| {
            j.* = sum;
            sum = try math.add(usize, sum, q.reads);
        }
        if (sum != p.deliveries.len or @as(u128, p.report.open) + 2 * @as(u128, p.report.traffic) != sum) return error.InvalidPlan;
        var moves: std.ArrayList(Move) = .empty;
        errdefer moves.deinit(a);
        for (p.deliveries, 0..) |d, i| {
            const v = d.source;
            if (d.task >= p.tasks.len or seen[d.task] != v.local or v.local >= p.tasks[d.task].reads) return error.InvalidPlan;
            const order = i < p.report.open;
            const k = if (order) i else (i - p.report.open) % p.report.traffic;
            if (v.open != order or v.index != k) return error.InvalidPlan;
            seen[d.task] += 1;
            const dest = offsets[d.task] + v.local;
            if (moves.getLastOrNull()) |prev| if (prev.contiguous(d.task, v, dest)) {
                moves.items[moves.items.len - 1].count += 1;
                continue;
            };
            try moves.append(a, .{ .task = d.task, .open = v.open, .source = v.index, .dest = dest, .count = 1 });
        }
        return .{ .allocator = a, .offsets = offsets, .moves = try moves.toOwnedSlice(a), .pins = p.report.open, .shared = p.report.traffic, .total = sum };
    }
    pub fn pack(m: Map, a: A, pins: Words, shared: Words) !Words {
        try pins.check(m.pins);
        try shared.check(m.shared);
        var answer = try Words.blank(a, m.total);
        errdefer answer.deinit(a);
        for (m.moves) |part| try part.run(answer, if (part.open) pins else shared);
        return answer;
    }

    /// Verify all local offsets from the original task addresses. This
    /// check does not use the coalesced moves.
    pub fn verify(m: Map, p: tasks.Plan, pins: Words, shared: Words, answer: Words) !void {
        try pins.check(p.report.open);
        try shared.check(p.report.traffic);
        try answer.check(p.deliveries.len);
        if (m.offsets.len != p.tasks.len or m.pins != pins.len or m.shared != shared.len or m.total != answer.len) return error.InvalidShape;
        var cursor: usize = 0;
        for (p.tasks, m.offsets) |q, j| {
            if (j != cursor) return error.InvalidOffset;
            cursor = try math.add(usize, cursor, q.reads);
        }
        if (cursor != m.total) return error.InvalidShape;
        for (p.deliveries) |d| {
            const v = d.source;
            const src = if (v.open) pins else shared;
            if (d.task >= m.offsets.len or v.local >= p.tasks[d.task].reads) return error.InvalidPlan;
            if (try src.bit(v.index) != try answer.bit(m.offsets[d.task] + v.local)) return error.WrongDelivery;
        }
    }
};

test "unaligned packed ranges include all cross-word tails" {
    const a = t.allocator;
    var bits: [197]u1 = undefined;
    for (&bits, 0..) |*x, i| x.* = @truncate((i * 19 + 7) / 5);
    var src = try Words.init(a, &bits);
    defer src.deinit(a);
    var dst = try Words.blank(a, 207);
    defer dst.deinit(a);
    for ([_]usize{ 1, 7, 63, 64, 65, 125, 130 }) |n| for (0..67) |i| {
        const j = (3 * i + 5) % 67;
        @memset(dst.data, 0);
        const mv = Move{ .task = 0, .open = true, .source = i, .dest = j, .count = n };
        try mv.run(dst, src);
        for (0..207) |v| try t.expectEqual(if (v >= j and v < j + n) bits[i + v - j] else 0, try dst.bit(v));
    };
    dst.data[3] |= 1 << 16;
    try t.expectError(error.NonzeroTail, dst.check(207));
}
