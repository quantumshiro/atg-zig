//! Fixed slots and boundary identifications for a scale-one subdivision.
//! Blueprint counts remain available when no materialized list would fit.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;

pub fn word(bits: u128) !usize {
    if (bits >= @bitSizeOf(usize)) return error.Overflow;
    return @as(usize, 1) << @intCast(bits);
}
fn narrow(x: u128) !usize {
    return math.cast(usize, x) orelse error.Overflow;
}

pub const Counts = struct {
    /// All three fields are base-two logarithms of integer counts.
    groups: u128,
    width: u128,
    positions: u128,
};

pub const Blueprint = struct {
    g: u64,
    w: u8,
    d: u128,
    levels: u128,
    moves: u128,
    radix_bits: u128,
    residual_bits: u128,

    pub fn init(g: u64, w: u8) !Blueprint {
        if (w == 0) return error.InvalidScale;
        if (w >= 128) return error.Overflow;
        const d = @as(u128, 1) << @intCast(w);
        const q = try math.mul(u128, 9, d - 1);
        const turns = try math.mul(u128, 2, q);
        _ = try math.add(u128, turns, g);
        return .{
            .g = g,
            .w = w,
            .d = d,
            .levels = q,
            .moves = turns + 1,
            .radix_bits = g / (9 * d),
            .residual_bits = g % (9 * d),
        };
    }

    pub fn counts(s: Blueprint, j: u128) !Counts {
        if (j >= s.moves) return error.InvalidIndex;
        const level = @min(j, s.moves - 1 - j);
        if (level == s.levels) {
            const positions = s.g + 2 * level;
            const groups = level * s.radix_bits;
            return .{ .groups = groups, .width = positions - groups, .positions = positions };
        }
        const width = 2 + 9 * s.radix_bits;
        const positions = s.g + 2 * (level + 1);
        return .{ .groups = positions - width, .width = width, .positions = positions };
    }

    /// Sum over stages of positions per external word on one side.
    /// The expression (11*4^q - 8)/3 is evaluated here by its recurrence.
    pub fn ratio(s: Blueprint) !u128 {
        var r: u128 = 1;
        var left = s.levels;
        while (left != 0) : (left -= 1) r = try math.add(u128, 8, try math.mul(u128, 4, r));
        return r;
    }

    pub fn chain(s: Blueprint, k: usize) !u128 {
        if (k == 0) return error.InvalidDimension;
        return math.mul(u128, 32 * @as(u128, k), try math.mul(u128, s.d, s.d));
    }
};

pub const Mode = enum {
    /// Includes every unused padded position of the recursive construction.
    paper,
    /// When D = 1, carry all words directly, with a single full group
    /// in every stage. Only the middle stage permutes the words.
    small,
};

pub const Stage = struct {
    first: usize,
    width: usize,
    groups: usize,
    /// Number of consecutive blocks in the local parent list before
    /// splitting by color. Zero denotes the middle stage.
    blocks: usize,

    pub fn len(s: Stage) usize {
        return s.width * s.groups;
    }
    pub fn contains(s: Stage, x: usize) bool {
        return x >= s.first and x - s.first < s.len();
    }
    pub fn row(s: Stage, x: usize) !usize {
        if (!s.contains(x)) return error.InvalidIndex;
        return (x - s.first) / s.width;
    }
    pub fn offset(s: Stage, x: usize) !usize {
        if (!s.contains(x)) return error.InvalidIndex;
        return (x - s.first) % s.width;
    }
    pub fn same(s: Stage, x: usize, y: usize) bool {
        return s.contains(x) and s.contains(y) and (x - s.first) / s.width == (y - s.first) / s.width;
    }
};

pub const Plan = struct {
    spec: Blueprint,
    mode: Mode,
    n: usize,
    levels: usize,
    colors: usize,
    depth: usize,
    block: usize,
    quota: usize,
    positions: usize,
    tiles: usize,
    stages: []const Stage,

    pub fn init(a: Allocator, g: u64, w: u8, mode: Mode) !Plan {
        const s = try Blueprint.init(g, w);
        if (mode == .small and s.radix_bits != 0) return error.MultipleColors;
        const n = try word(g);
        const q = try narrow(s.levels);
        const moves = try narrow(s.moves);
        const tiles = try math.mul(usize, n, moves);
        const block = try word(9 * s.radix_bits);
        const quota = try word(2 + 8 * s.radix_bits);
        const colors = try word(s.radix_bits);
        const positions = switch (mode) {
            .small => tiles,
            .paper => try math.mul(usize, n, try narrow(try s.ratio())),
        };
        const slots = try a.alloc(Stage, moves);
        errdefer a.free(slots);
        var first: usize = 0;
        for (slots, 0..) |*slot, j| {
            if (mode == .small) {
                slot.* = .{ .first = first, .width = n, .groups = 1, .blocks = 0 };
            } else {
                const counts = try s.counts(j);
                const groups = try word(counts.groups);
                const width = try word(counts.width);
                const level = @min(j, moves - 1 - j);
                const blocks = if (j == q) 0 else groups / try word(level * s.radix_bits);
                slot.* = .{ .first = first, .width = width, .groups = groups, .blocks = blocks };
            }
            first += slot.len();
        }
        std.debug.assert(first == positions);
        return .{ .spec = s, .mode = mode, .n = n, .levels = q, .colors = colors, .depth = try narrow(s.radix_bits), .block = block, .quota = quota, .positions = positions, .tiles = tiles, .stages = slots };
    }
    pub fn deinit(p: *Plan, a: Allocator) void {
        a.free(p.stages);
        p.* = undefined;
    }

    /// Index in the list for an inner color. The colored slots of an
    /// outer block are laid out in (color, counter) order.
    pub fn inward(p: Plan, s: Stage, x: usize) !usize {
        if (s.blocks == 0 or !s.contains(x)) return error.InvalidIndex;
        const index = x - s.first;
        const b = index / s.width;
        const color = index % s.width / p.quota;
        return ((b / s.blocks * p.colors + color) * s.blocks + b % s.blocks) * p.quota + index % p.quota;
    }

    pub fn outward(p: Plan, s: Stage, index: usize) !usize {
        if (s.blocks == 0 or index >= s.len()) return error.InvalidIndex;
        const bin = index / p.quota;
        const tagged = bin / s.blocks;
        const b = tagged / p.colors * s.blocks + bin % s.blocks;
        return s.first + b * s.width + tagged % p.colors * p.quota + index % p.quota;
    }

    /// Low slots identify old labels. High slots on this side have
    /// no incoming (respectively outgoing) wire.
    pub fn padded(p: Plan, s: Stage, index: usize) !usize {
        if (s.blocks == 0) {
            if (index >= s.len()) return error.InvalidIndex;
            return s.first + index;
        }
        if (index >= s.len() / 4) return error.InvalidIndex;
        return s.first + index / p.block * s.width + index % p.block;
    }

    pub fn old(p: Plan, s: Stage, x: usize) !?usize {
        if (!s.contains(x)) return error.InvalidIndex;
        const index = x - s.first;
        if (s.blocks == 0) return index;
        const digit = index % s.width;
        if (digit >= p.block) return null;
        return index / s.width * p.block + digit;
    }

    /// Fixed outer labels. These do not depend on any tag.
    pub fn start(p: Plan, i: usize) !usize {
        if (i >= p.n) return error.InvalidIndex;
        return p.padded(p.stages[0], i);
    }
    pub fn finish(p: Plan, i: usize) !usize {
        if (i >= p.n) return error.InvalidIndex;
        return p.padded(p.stages[p.stages.len - 1], i);
    }

    /// Cable from an output of stage j to an input of stage j+1.
    pub fn next(p: Plan, j: usize, x: usize) !?usize {
        if (j >= p.stages.len - 1) return error.InvalidIndex;
        const a = p.stages[j];
        const b = p.stages[j + 1];
        if (p.mode == .small) return try p.padded(b, (try p.old(a, x)).?);
        if (j < p.levels) return try p.padded(b, try p.inward(a, x));
        return try p.outward(b, try p.old(a, x) orelse return null);
    }
    /// Reverse the same cable, using j as the index of the input stage.
    pub fn previous(p: Plan, j: usize, x: usize) !?usize {
        if (j == 0 or j >= p.stages.len) return error.InvalidIndex;
        const b = p.stages[j];
        const a = p.stages[j - 1];
        if (p.mode == .small) return try p.padded(a, (try p.old(b, x)).?);
        if (j <= p.levels) return try p.outward(a, try p.old(b, x) orelse return null);
        return try p.padded(a, try p.inward(b, x));
    }
};

test "symbolic subdivision preserves all residual bits" {
    const t = std.testing;
    const s = try Blueprint.init(71, 1);
    try t.expectEqual(3, s.radix_bits);
    try t.expectEqual(17, s.residual_bits);
    try t.expectEqual(19, s.moves);
    try t.expectEqual(128, try s.chain(1));
    try t.expectEqualDeep(Counts{ .positions = 73, .width = 29, .groups = 44 }, try s.counts(0));
    try t.expectEqualDeep(Counts{ .positions = 89, .width = 62, .groups = 27 }, try s.counts(9));
    try t.expectEqual(try s.counts(7), try s.counts(11));
    try t.expectError(error.InvalidIndex, s.counts(19));
    const large = try Blueprint.init(1_000_003, 18);
    try t.expectEqual(0, large.radix_bits);
    try t.expectError(error.Overflow, large.ratio());
    try t.expectError(error.Overflow, Plan.init(t.allocator, 5, 9, .paper));
    try t.expectError(error.MultipleColors, Plan.init(t.allocator, 18, 1, .small));
}

test "all boundary maps invert on sparse and padded addresses" {
    const t = std.testing;
    for ([_]u64{ 1, 18, 37 }) |g| {
        if (g + 20 >= @bitSizeOf(usize)) continue;
        var p = try Plan.init(t.allocator, g, 1, .paper);
        defer p.deinit(t.allocator);
        try t.expectEqual(p.n * 961192, p.positions);
        for (p.stages[0 .. p.stages.len - 1], 0..) |a, j| {
            const b = p.stages[j + 1];
            for ([_]usize{ 0, 1, a.len() / 3, a.len() - 1 }) |x| {
                const out = a.first + x;
                if (try p.next(j, out)) |y| {
                    try t.expect(b.contains(y));
                    try t.expectEqual(out, (try p.previous(j + 1, y)).?);
                } else try t.expect(j > p.levels and (try p.old(a, out)) == null);
            }
            for ([_]usize{ 0, 1, b.len() / 3, b.len() - 1 }) |x| {
                const in = b.first + x;
                if (try p.previous(j + 1, in)) |y| {
                    try t.expect(a.contains(y));
                    try t.expectEqual(in, (try p.next(j, y)).?);
                } else try t.expect(j + 1 < p.levels and (try p.old(b, in)) == null);
            }
        }
    }
}
