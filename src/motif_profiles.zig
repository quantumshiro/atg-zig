//! Settings of a single occurrence. Each weak composition specifies
//! the counts of the numbered terms, including repeated fine types.
const std = @import("std");
const math = std.math;
const t = std.testing;
const A = std.mem.Allocator;
const comb = @import("combinatorics.zig");
const grid = @import("grid.zig");
const six = @import("energy.zig").six;
const book = @import("motif_book.zig");
const local = @import("motif_local.zig");

pub const Profile = struct {
    index: ?usize,
    copies: usize,
    types: usize,
    size: usize,
    padding: [2]usize,

    pub fn find(a: A, source: book.Book, actual: [2]usize) !Profile {
        if (actual[0] == 0 and actual[1] == 0) return .{ .index = null, .copies = 0, .types = 0, .size = 1, .padding = .{ 0, 0 } };
        var d = try grid.Demand.init(a, &six.demand, &actual, source.menu.denominator, source.m);
        defer d.deinit();
        const index = try source.menu.find(d.grid[0..2].*);
        const types = source.rows[index].kinds.len;
        const n = try math.add(usize, d.copies, types - 1);
        return .{ .index = index, .copies = d.copies, .types = types, .size = try comb.binomial(n, types - 1), .padding = d.padding[0..2].* };
    }

    /// Unrank by binary search on bar positions. Cost does not grow
    /// linearly in the number of copies for a two-type template.
    pub fn unrank(p: Profile, i: usize, out: []usize) !void {
        if (out.len != p.types) return error.InvalidShape;
        if (i >= p.size) return error.InvalidIndex;
        if (p.types == 0) return;
        var remaining = p.copies;
        var k = i;
        for (out[0 .. out.len - 1], 0..) |*v, j| {
            const bars = p.types - j - 1;
            const n = try math.add(usize, remaining, bars);
            const total = try comb.binomial(n, bars);
            var lo: usize = 0;
            var hi = remaining;
            while (lo < hi) {
                const mid = hi - (hi - lo) / 2;
                if (total - try comb.binomial(n - mid, bars) <= k) lo = mid else hi = mid - 1;
            }
            k -= total - try comb.binomial(n - lo, bars);
            v.* = lo;
            remaining -= lo;
        }
        out[out.len - 1] = remaining;
    }

    pub fn rank(p: Profile, counts: []const usize) !usize {
        if (counts.len != p.types) return error.InvalidShape;
        var left = p.copies;
        var k: usize = 0;
        for (counts, 0..) |v, i| {
            if (v > left) return error.WrongHistogram;
            const bars = p.types - i - 1;
            const n = try math.add(usize, left, bars);
            k = try math.add(usize, k, try comb.binomial(n, bars) - try comb.binomial(n - v, bars));
            left -= v;
        }
        if (left != 0) return error.WrongHistogram;
        return k;
    }

    pub fn at(p: Profile, a: A, source: book.Book, actual: [2]usize, i: usize, limits: local.Limits) !local.Occurrence {
        const idx = p.index orelse return error.NoncanonicalZero;
        const counts = try a.alloc(usize, p.types);
        defer a.free(counts);
        try p.unrank(i, counts);
        return local.Occurrence.init(a, source, idx, actual, counts, limits);
    }
};

test "weak composition ranks are canonical and skip enormous counts" {
    for (1..7) |k| {
        var counts: [6]usize = undefined;
        const p = Profile{ .index = 0, .types = k, .copies = 7, .size = try comb.binomial(7 + k - 1, k - 1), .padding = .{ 0, 0 } };
        var sum: usize = 0;
        for (0..p.size) |i| {
            try p.unrank(i, counts[0..k]);
            try t.expectEqual(i, try p.rank(counts[0..k]));
            sum += try comb.multinomial(counts[0..k]);
        }
        try t.expectEqual(try math.powi(usize, k, 7), sum);
    }
    const n = math.maxInt(usize);
    const p = Profile{ .index = 0, .types = 2, .copies = n - 1, .size = n, .padding = .{ 0, 0 } };
    var out: [2]usize = undefined;
    try p.unrank(n - 2, &out);
    try t.expectEqual([2]usize{ n - 2, 1 }, out);
    try t.expectEqual(n - 2, try p.rank(&out));
    try t.expectError(error.WrongHistogram, p.rank(&.{ n - 1, 1 }));
}
