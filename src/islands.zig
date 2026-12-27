//! Section 11. Stop the halving iteration, charge the graph blocks
//! and fix one common cap for all cells of all global descriptors.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const rounds = @import("rounds.zig");
const halving = @import("halving.zig");
const routing = @import("routing.zig");

fn add(x: u128, y: u128) !u128 {
    return math.add(u128, x, y);
}
fn mul(x: u128, y: u128) !u128 {
    return math.mul(u128, x, y);
}

pub const Scale = struct {
    /// Total elementary factors. Their arity is P.
    factors: u128,
    pins: u128,
    /// Old slots per block b, and old blocks per graph block H.
    slots: u128,
    copies: u128,
    budget: u128,
    /// Upper envelope C_S and first cutoff floor(a log₂ h).
    coefficient: u128,
    first: u192,

    pub fn choose(s: Scale) !Stop {
        if (!math.isPowerOfTwo(s.factors) or !math.isPowerOfTwo(s.slots) or !math.isPowerOfTwo(s.copies) or s.pins == 0 or s.coefficient == 0) return error.InvalidScale;
        const old = s.factors / s.slots;
        const blocks = old / s.copies;
        if (blocks == 0) return error.Indivisible;
        const e = try mul(s.factors, s.pins);
        if (s.budget < e) return error.SizeTooSmall;
        const base = 1 + (s.budget - 1) / old;
        const graph = try mul(base, s.copies);
        const size = try mul(graph, blocks);
        const x = try mul(size, s.coefficient);
        const second = math.log2_int(u128, x / e);
        const n: u7 = @intCast(@max(1, @min(s.first, second)));
        const d = (if (s.first >= 128) 0 else @as(u129, s.budget >> @intCast(s.first))) + e;
        const part = @as(u256, d) << n;
        if (part > @as(u256, 4) * x or x > @as(u512, 2) * s.coefficient * part) return error.InconsistentScale;
        var ref = halving.Reference{ .numerator = x };
        for (0..n) |_| ref = try ref.half();
        return .{ .e = e, .old = old, .blocks = blocks, .base = base, .graph = graph, .size = size, .start = x, .second = second, .depth = n, .final = ref, .proxy = d };
    }
    /// Symbolic first cutoff with the rate proved in Section 10.
    pub fn rate(log_h: u192, a: rounds.Assumptions) u192 {
        return @intCast(@as(u256, log_h) / a.rateDenominator());
    }
};

pub const Stop = struct {
    e: u128,
    old: u128,
    blocks: u128,
    base: u128,
    graph: u128,
    size: u128,
    start: u128,
    second: u7,
    depth: u7,
    final: halving.Reference,
    proxy: u129,

    pub fn check(q: Stop, s: Scale) !void {
        if (!std.meta.eql(q, try s.choose())) return error.InconsistentScale;
    }
};

test "either cutoff may govern and the last partial halving is exact" {
    var s = Scale{ .factors = 64, .pins = 3, .slots = 4, .copies = 2, .budget = 1001, .coefficient = 3, .first = 1 };
    const q = try s.choose();
    try t.expectEqual(192, q.e);
    try t.expectEqual(8, q.blocks);
    try t.expectEqual(63, q.base);
    try t.expectEqual(3024, q.start);
    try t.expectEqual(1, q.depth);
    try t.expectEqual(692, q.proxy);
    s.first = math.maxInt(u192);
    const z = try s.choose();
    try t.expectEqual(3, z.depth);
    try t.expectEqual(378, z.final.numerator);
    try t.expectEqual(192, z.proxy);
    try t.expectError(error.InconsistentScale, q.check(s));
    s.copies = 32;
    try t.expectError(error.Indivisible, s.choose());
    const odd = try (Scale{ .factors = 1, .slots = 1, .pins = 1, .copies = 1, .budget = 3, .coefficient = 1, .first = 0 }).choose();
    try t.expectEqual(1, odd.depth);
    try t.expectEqual(3, odd.final.numerator);
    try t.expectEqual(1, odd.final.shift);
}

const Record = struct {
    id: usize,
    cap: u128,
    fn before(a: Record, b: Record) bool {
        return a.cap > b.cap or (a.cap == b.cap and a.id < b.id);
    }
};

/// A descriptor-independent cap. Both limits can be chosen
/// conservatively, before any local settings or messages are supplied.
pub const Layout = struct {
    blocks: usize,
    total: u128,
    peak: u128,
    cells: usize,
    width: usize,
    limit: u129,

    pub fn init(blocks: usize, total: u128, peak: u128) !Layout {
        if (!math.isPowerOfTwo(blocks) or peak > total) return error.InvalidShape;
        const cells = if (peak == 0) blocks else math.floorPowerOfTwo(usize, @intCast(@min(blocks, total / peak)));
        return .{ .blocks = blocks, .total = total, .peak = peak, .cells = cells, .width = blocks / cells, .limit = @as(u129, 2) * total / cells };
    }

    pub fn observe(rows: []const []const u128) !Layout {
        if (rows.len == 0) return error.InvalidShape;
        var total: u128 = 0;
        var peak: u128 = 0;
        for (rows) |r| {
            if (r.len != rows[0].len) return error.InvalidShape;
            var sum: u128 = 0;
            for (r) |x| {
                sum = try add(sum, x);
                peak = @max(peak, x);
            }
            total = @max(total, sum);
        }
        return init(rows[0].len, total, peak);
    }

    fn shape(p: Layout, len: usize) !void {
        if (len != p.blocks or !std.meta.eql(p, try init(p.blocks, p.total, p.peak))) return error.InvalidShape;
    }
    /// Enforce the common ratio bound that prevents an arbitrarily
    /// large increase in the number of factors per hardware block.
    pub fn bound(p: Layout, ratio: u128) !void {
        try p.shape(p.blocks);
        if (ratio == 0 or @as(u256, p.blocks) * p.peak > @as(u256, ratio) * p.total) return error.RatioExceeded;
        if (p.width > 2 * @as(u256, ratio)) return error.InvalidShape;
    }

    pub fn assign(p: Layout, a: A, caps: []const u128) !Assignment {
        try p.shape(caps.len);
        const records = try a.alloc(Record, p.blocks);
        defer a.free(records);
        var sum: u128 = 0;
        for (caps, records, 0..) |n, *r, i| {
            if (n > p.peak) return error.PeakExceeded;
            if (n > p.total - sum) return error.TotalExceeded;
            sum += n;
            r.* = .{ .id = i, .cap = n };
        }
        try routing.sort(Record, a, records, Record.before);
        const slots = try a.alloc(Slot, p.blocks);
        errdefer a.free(slots);
        const loads = try a.alloc(u128, p.cells);
        errdefer a.free(loads);
        @memset(loads, 0);
        for (records, 0..) |r, j| {
            const cell = j % p.cells;
            slots[cell * p.width + j / p.cells] = .{ .block = r.id, .start = loads[cell], .cap = r.cap };
            loads[cell] += r.cap;
        }
        const out = Assignment{ .allocator = a, .slots = slots, .loads = loads };
        try out.verify(a, p, caps);
        return out;
    }
};
pub const Slot = struct { block: usize, start: u128, cap: u128 };
pub const Assignment = struct {
    allocator: A,
    /// Cell-major ordering. Start is a relative word offset in that cell.
    slots: []Slot,
    loads: []u128,
    pub fn deinit(self: *Assignment) void {
        self.allocator.free(self.slots);
        self.allocator.free(self.loads);
        self.* = undefined;
    }
    pub fn verify(self: Assignment, a: A, p: Layout, caps: []const u128) !void {
        try p.shape(caps.len);
        if (self.slots.len != p.blocks or self.loads.len != p.cells) return error.InvalidShape;
        const seen = try a.alloc(bool, p.blocks);
        defer a.free(seen);
        @memset(seen, false);
        var sum: u128 = 0;
        var previous: ?Record = null;
        for (0..p.blocks) |i| {
            const start = (i % p.cells) * p.width;
            const j = start + i / p.cells;
            const item = self.slots[j];
            if (item.block >= p.blocks or seen[item.block]) return error.InvalidOrder;
            seen[item.block] = true;
            if (item.cap != caps[item.block] or item.cap > p.peak or item.cap > p.total - sum) return error.InvalidCharge;
            sum += item.cap;
            const rec = Record{ .id = item.block, .cap = item.cap };
            if (previous) |v| if (!Record.before(v, rec)) return error.InvalidOrder;
            previous = rec;
            const offset = if (j == start) 0 else try add(self.slots[j - 1].start, self.slots[j - 1].cap);
            if (item.start != offset) return error.InvalidOffset;
            if (j + 1 == start + p.width) {
                const end = try add(offset, item.cap);
                if (self.loads[i % p.cells] != end or end > p.limit) return error.InvalidLoad;
            }
        }
    }
    /// Apply the same permutation to equally sized runs of elementary
    /// labels, settings bits, or any other per-block payload.
    pub fn gather(self: Assignment, comptime T: type, a: A, values: []const T) ![]T {
        if (self.slots.len == 0 or values.len % self.slots.len != 0) return error.InvalidShape;
        const span = values.len / self.slots.len;
        const out = try a.alloc(T, values.len);
        errdefer a.free(out);
        for (self.slots, 0..) |v, i| {
            if (v.block >= self.slots.len) return error.InvalidOrder;
            @memcpy(out[span * i ..][0..span], values[span * v.block ..][0..span]);
        }
        return out;
    }
};

test "one geometry covers multiple descriptors including ties and zero loads" {
    const a = t.allocator;
    const rows = [_][]const u128{ &.{ 1, 7, 2, 4, 7, 3, 2, 6 }, &.{ 2, 1, 0, 0, 0, 0, 0, 0 } };
    const p = try Layout.observe(&rows);
    try t.expectEqual(4, p.cells);
    try t.expectEqual(16, p.limit);
    try p.bound(2);
    try t.expectError(error.RatioExceeded, p.bound(1));
    var q = try p.assign(a, rows[0]);
    defer q.deinit();
    try t.expectEqualSlices(u128, &.{ 10, 9, 8, 5 }, q.loads);
    const labels = try q.gather(u8, a, "aAbBcCdDeEfFgGhH");
    defer a.free(labels);
    try t.expectEqualStrings("bBfFeEcChHgGdDaA", labels);
    q.slots[1].start += 1;
    try t.expectError(error.InvalidOffset, q.verify(a, p, rows[0]));
    const z = try Layout.init(4, 0, 0);
    try t.expectEqual(4, z.cells);
    var all = try z.assign(a, &.{ 0, 0, 0, 0 });
    defer all.deinit();
    try all.verify(a, z, &.{ 0, 0, 0, 0 });
    try t.expectError(error.PeakExceeded, p.assign(a, &.{ 8, 1, 1, 1, 0, 0, 0, 0 }));
    try t.expectError(error.TotalExceeded, p.assign(a, &.{ 7, 7, 7, 7, 7, 7, 7, 7 }));
}

pub const family = @import("island_family.zig");
pub const pack = @import("island_pack.zig");
pub const accounting = @import("island_measure.zig");
test {
    std.testing.refAllDecls(family);
    std.testing.refAllDecls(pack);
    std.testing.refAllDecls(accounting);
}
