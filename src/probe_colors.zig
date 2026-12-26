//! Hardwired color strings and an advised greedy split. For a materialized
//! permutation on a 64-bit target, floor(g/(9d)) <= 3 since W >= 1.
//! Larger symbolic counts are handled by Blueprint and the general proof.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;

pub const Shape = struct {
    colors: usize,
    quota: usize,
    block: usize,
    square: usize,
    rows: usize,
    bits: usize,
    valid: u128,

    pub fn init(depth: usize) !Shape {
        if (depth > 3) return error.Overflow;
        const d = @as(usize, 1) << @intCast(depth);
        const bits = 32 * (depth + 1);
        return .{ .colors = d, .quota = @as(usize, 4) << @intCast(8 * depth), .block = @as(usize, 1) << @intCast(9 * depth), .square = d * d, .rows = d * d * d * d, .bits = bits, .valid = @as(u128, math.maxInt(u128)) >> @as(u7, @intCast(128 - bits)) };
    }

    pub fn key(s: Shape, u: usize, v: usize) !usize {
        if (u >= s.block or v >= s.block) return error.InvalidIndex;
        return (u % s.square) * s.square + (v % s.square);
    }
};

pub const Advice = struct {
    shape: Shape,
    strings: []const u8,
    /// For each color, one bit mask per row.
    hits: []const u128,

    pub fn init(a: Allocator, depth: usize, rows: []const u8) !Advice {
        const s = try Shape.init(depth);
        if (rows.len != s.rows * s.bits) return error.InvalidShape;
        const strings = try a.dupe(u8, rows);
        errdefer a.free(strings);
        const hits = try a.alloc(u128, s.rows * s.colors);
        errdefer a.free(hits);
        @memset(hits, 0);
        for (strings, 0..) |color, i| {
            if (color >= s.colors) return error.InvalidColor;
            hits[color * s.rows + i / s.bits] |= @as(u128, 1) << @intCast(i % s.bits);
        }
        const x = Advice{ .shape = s, .strings = strings, .hits = hits };
        try x.validate();
        return x;
    }

    /// A complete cycle fits in every materialized row. This family
    /// satisfies the same tail condition with zero heavy rows.
    pub fn cyclic(a: Allocator, depth: usize) !Advice {
        const s = try Shape.init(depth);
        const data = try a.alloc(u8, s.rows * s.bits);
        defer a.free(data);
        for (data, 0..) |*x, i| x.* = @intCast((i / s.bits + i % s.bits) % s.colors);
        return init(a, depth, data);
    }

    pub fn deinit(x: *Advice, a: Allocator) void {
        a.free(x.strings);
        a.free(x.hits);
        x.* = undefined;
    }

    pub fn validate(x: Advice) !void {
        const s = x.shape;
        if (s.colors == 0 or s.colors > 8 or !math.isPowerOfTwo(s.colors) or
            !std.meta.eql(s, try Shape.init(@ctz(s.colors))) or
            x.strings.len != s.rows * s.bits or x.hits.len != s.rows * s.colors) return error.InvalidShape;
        for (0..s.rows) |row| {
            var used: u128 = 0;
            for (0..s.colors) |c| {
                const mask = x.hits[s.rows * c + row];
                if ((mask & used) != 0) return error.InvalidMask;
                used |= mask;
            }
            if (used != s.valid) return error.InvalidMask;
        }
        for (x.strings, 0..) |c, i| {
            if (c >= s.colors) return error.InvalidColor;
            const mask = x.hits[s.rows * c + i / s.bits];
            if (mask & (@as(u128, 1) << @intCast(i % s.bits)) == 0) return error.InvalidMask;
        }
        const limit = @as(usize, 1) << @intCast(s.colors);
        for (0..limit) |set| {
            if (4 * @as(usize, @popCount(set)) > s.colors) continue;
            var heavy: usize = 0;
            for (0..s.rows) |row| {
                var mask: u128 = 0;
                var rest = set;
                while (rest != 0) : (rest &= rest - 1) mask |= x.hits[s.rows * @as(usize, @ctz(rest)) + row];
                if (2 * @as(usize, @popCount(mask)) >= s.bits) heavy += 1;
            }
            if (heavy >= s.colors) return error.BadAdvice;
        }
    }
};

pub const Stats = struct {
    blocks: usize = 0,
    records: usize = 0,
    scans: usize = 0,
    updates: usize = 0,

    pub fn paid(s: Stats, x: Shape) bool {
        const space = @as(u128, s.blocks) * x.block;
        return @as(u128, x.colors) * s.scans <= space and
            @as(u128, s.updates) <= @as(u128, s.blocks) * x.colors;
    }
};

const Block = struct {
    counts: [8]usize = @splat(0),
    seen: usize = 0,
    mask: []u128 = &.{},

    fn bits(b: Block, i: usize) u128 {
        return if (b.mask.len == 0) 0 else b.mask[i];
    }
    fn bump(b: *Block, a: Allocator, r: Advice, c: usize, stats: *Stats) !usize {
        const s = r.shape;
        const offset = b.counts[c];
        if (offset >= s.quota or b.seen >= s.block) return error.BlockOverflow;
        if (offset + 1 == s.quota) {
            if (b.mask.len == 0) {
                b.mask = try a.alloc(u128, s.rows);
                @memset(b.mask, 0);
            }
            for (b.mask, r.hits[c * s.rows ..][0..s.rows]) |*z, h| z.* |= h;
            stats.updates += 1;
        }
        b.counts[c] += 1;
        b.seen += 1;
        return offset;
    }
};

pub const Choice = struct { color: usize, left: usize, right: usize };

const Map = std.AutoHashMap(usize, Block);
pub const Painter = struct {
    a: Allocator,
    advice: Advice,
    left: Map,
    right: Map,
    stats: Stats = .{},

    pub fn init(a: Allocator, r: Advice) Painter {
        return .{ .a = a, .advice = r, .left = Map.init(a), .right = Map.init(a) };
    }
    pub fn deinit(p: *Painter) void {
        for ([_]*Map{ &p.left, &p.right }) |table| {
            var values = table.valueIterator();
            while (values.next()) |b| p.a.free(b.mask);
            table.deinit();
        }
        p.* = undefined;
    }

    fn block(p: *Painter, map: *Map, id: usize) !*Block {
        const e = try map.getOrPut(id);
        if (!e.found_existing) {
            e.value_ptr.* = .{};
            p.stats.blocks += 1;
        }
        return e.value_ptr;
    }

    /// One pair in increasing record order. x and y are unpadded
    /// input and output addresses in the parent lists.
    pub fn pick(p: *Painter, x: usize, y: usize) !Choice {
        const r = p.advice;
        const s = r.shape;
        const left = try p.block(&p.left, x / s.block);
        const right = try p.block(&p.right, y / s.block);
        const row = try s.key(x % s.block, y % s.block);
        const free = s.valid & ~(left.bits(row) | right.bits(row));
        const c: usize = if (free != 0) r.strings[row * s.bits + @as(usize, @ctz(free))] else find: {
            p.stats.scans += 1;
            for (0..s.colors) |i| {
                if (left.counts[i] < s.quota and right.counts[i] < s.quota) break :find i;
            }
            return error.NoColor;
        };
        if (left.seen >= s.block or right.seen >= s.block) return error.BlockOverflow;
        const lo = try left.bump(p.a, r, c, &p.stats);
        const hi = try right.bump(p.a, r, c, &p.stats);
        p.stats.records += 1;
        return .{ .color = c, .left = lo, .right = hi };
    }
};

test "periodic rows, invalid advice, and deterministic counters" {
    const t = std.testing;
    const a = t.allocator;
    var r = try Advice.cyclic(a, 1);
    defer r.deinit(a);
    var p = Painter.init(a, r);
    defer p.deinit();
    for (0..r.shape.block) |i| {
        const c = try p.pick(i, i);
        try t.expectEqual(i % 2, c.color);
        try t.expectEqual(i / 2, c.left);
        try t.expectEqual(i / 2, c.right);
    }
    try t.expectError(error.BlockOverflow, p.pick(0, 0));
    try t.expect(p.stats.paid(r.shape));
    const s = try Shape.init(2);
    const bad = try a.alloc(u8, s.rows * s.bits);
    defer a.free(bad);
    @memset(bad, 0);
    try t.expectError(error.BadAdvice, Advice.init(a, 2, bad));
    bad[0] = 4;
    try t.expectError(error.InvalidColor, Advice.init(a, 2, bad));
}

test "an exceptionally bad row can trigger the linear scan" {
    const t = std.testing;
    const a = t.allocator;
    var old = try Advice.cyclic(a, 3);
    defer old.deinit(a);
    const data = try a.dupe(u8, old.strings);
    defer a.free(data);
    @memset(data[0..old.shape.bits], 0);
    var r = try Advice.init(a, 3, data);
    defer r.deinit(a);
    var p = Painter.init(a, r);
    defer p.deinit();
    const b = try p.block(&p.left, 0);
    b.counts[0] = r.shape.quota - 1;
    b.seen = r.shape.quota - 1;
    _ = try p.pick(0, 0);
    const r2 = try p.pick(r.shape.square, r.shape.square);
    try t.expectEqual(1, r2.color);
    try t.expectEqual(1, p.stats.updates);
    try t.expectEqual(1, p.stats.scans);
    try t.expect(p.stats.paid(r.shape));
}
