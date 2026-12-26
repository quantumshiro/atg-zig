//! Appendix B.6. A maximizing element of the common zonotope Q
//! with simultaneous witnesses for all translates in the intersection.
const std = @import("std");
const comb = @import("combinatorics.zig");
const exterior = @import("exterior.zig");
const layout = @import("layout.zig");
const finite = @import("algebra.zig").Ops(f64).check;
const Allocator = std.mem.Allocator;
const math = std.math;

/// In lexicographic order on unordered pairs. A choice stores an endpoint
/// index, so positions and scores can be added symbolically, including ties.
pub const Cap = struct {
    allocator: Allocator,
    pivot: usize,
    choices: []usize,
    top: f64,
    value: f64,

    pub fn deinit(self: *Cap) void {
        self.allocator.free(self.choices);
        self.* = undefined;
    }

    fn minimum(w: []const f64, subset: []const usize) !usize {
        if (subset.len == 0) return error.EmptySet;
        try layout.checkSet(w.len, subset);
        for (w) |x| _ = try finite(x);
        var best = subset[0];
        for (subset[1..]) |j| {
            if (w[j] < w[best] or (w[j] == w[best] and j < best)) best = j;
        }
        return best;
    }

    /// The minimizing index is fixed before orienting tied pairs. The
    /// resulting choice q attains h_Q. Then q+b_pivot lies in every Q+b_j
    /// for j in the subset.
    pub fn init(a: Allocator, w: []const f64, subset: []const usize) !Cap {
        const pivot = try minimum(w, subset);
        const choices = try a.alloc(usize, try comb.binomial(w.len, 2));
        errdefer a.free(choices);
        var value: f64 = 0;
        var k: usize = 0;
        for (0..w.len) |i| {
            for (i + 1..w.len) |j| {
                const t = if (w[i] > w[j] or (w[i] == w[j] and i != pivot)) i else j;
                choices[k] = t;
                k += 1;
                value = try finite(value + w[t]);
            }
        }
        return .{ .allocator = a, .pivot = pivot, .choices = choices, .top = value, .value = try finite(value + w[pivot]) };
    }

    /// Verify a proposed witness. Endpoints must maximize their own pair.
    /// A pivot tie may only point away from the pivot. Any tie between
    /// two other indices can be resolved either way.
    pub fn verify(self: Cap, w: []const f64, subset: []const usize) !void {
        const low = try minimum(w, subset);
        if (!layout.contains(subset, self.pivot) or w[low] != w[self.pivot]) return error.InvalidCertificate;
        if (self.choices.len != try comb.binomial(w.len, 2)) return error.InvalidCertificate;
        var sum: f64 = 0;
        var k: usize = 0;
        for (0..w.len) |i| {
            for (i + 1..w.len) |j| {
                const t = self.choices[k];
                k += 1;
                if ((t != i and t != j) or w[t] != @max(w[i], w[j])) return error.InvalidCertificate;
                if (t == self.pivot and w[i] == w[j]) return error.InvalidCertificate;
                sum = try finite(sum + w[t]);
            }
        }
        if (self.top != sum or self.value != try finite(sum + w[self.pivot])) return error.InvalidCertificate;
    }

    /// Write the endpoint choices for q+b_pivot−b_j. Requires the
    /// certificate from init or verify and a fresh output buffer.
    pub fn switched(self: Cap, columns: usize, j: usize, out: []usize) !void {
        if (j >= columns or self.pivot >= columns) return error.InvalidIndex;
        if (out.len != self.choices.len or out.len != try comb.binomial(columns, 2)) return error.InvalidShape;
        @memcpy(out, self.choices);
        if (j == self.pivot) return;
        const k = try comb.subsetIndex(columns, &.{ @min(j, self.pivot), @max(j, self.pivot) });
        if (out[k] != j) return error.UnavailableSwitch;
        out[k] = self.pivot;
    }
};

/// At a fixed normal only the upper levels can have positive increments.
/// The full set gives the initial rank * minimum. For a proper subset
/// the gap is max(0, min(S) − max(Sᶜ)).
pub fn stage(b: exterior.Bases, w: []const f64, subset: []const usize) !f64 {
    if (w.len != b.columns) return error.InvalidShape;
    const lo = w[try Cap.minimum(w, subset)];
    if (subset.len == w.len) return finite(@as(f64, @floatFromInt(b.rank)) * lo);
    var outside: f64 = -math.inf(f64);
    for (w, 0..) |x, i| {
        if (!layout.contains(subset, i)) outside = @max(x, outside);
    }
    if (lo <= outside) return 0;
    const rank = try b.rankOn(subset);
    if (rank == 0) return 0;
    return finite(@as(f64, @floatFromInt(rank)) * (lo - outside));
}

/// Recover the weighted maximum from the level ranks of a verified
/// greedy certificate without visiting all 2^s−1 subsets.
pub fn byLevels(c: exterior.greedy.Certificate) !f64 {
    if (c.levels.len == 0) {
        if (c.selected.len != 0) return error.InvalidCertificate;
        return 0;
    }
    var total: f64 = 0;
    for (c.levels, 0..) |level, i| {
        _ = try finite(level.weight);
        if (level.rank > level.columns or level.rank > c.selected.len) return error.InvalidCertificate;
        if (i + 1 < c.levels.len) {
            const next = c.levels[i + 1];
            if (!(level.weight > next.weight) or level.columns >= next.columns or level.rank > next.rank) return error.InvalidCertificate;
            if (level.rank > 0) total += @as(f64, @floatFromInt(level.rank)) * (level.weight - next.weight);
        } else {
            if (level.rank != c.selected.len) return error.InvalidCertificate;
            total += @as(f64, @floatFromInt(level.rank)) * level.weight;
        }
    }
    return finite(total);
}

test "B.6 symbolic witnesses attain every translate, including tied labels" {
    const t = std.testing;
    const a = t.allocator;
    const w = [_]f64{ 2, -1, 2, 3 };
    const s = [_]usize{ 2, 0, 3 };
    var c = try Cap.init(a, &w, &s);
    defer c.deinit();
    try c.verify(&w, &s);
    try t.expectEqual(0, c.pivot);
    try t.expectEqual(15, c.top);
    try t.expectEqual(17, c.value);
    var target = [_]usize{0} ** 4;
    target[c.pivot] += 1;
    for (c.choices) |i| target[i] += 1;
    var out: [6]usize = undefined;
    for (s) |j| {
        try c.switched(4, j, &out);
        var witness = [_]usize{0} ** 4;
        witness[j] += 1;
        for (out) |i| witness[i] += 1;
        try t.expectEqualSlices(usize, &target, &witness);
    }
    try t.expectError(error.UnavailableSwitch, c.switched(4, 1, &out));
    c.choices[1] = 0;
    try t.expectError(error.InvalidCertificate, c.verify(&w, &s));
    try t.expectError(error.EmptySet, Cap.init(a, &w, &.{}));
    try t.expectError(error.DuplicateIndex, Cap.init(a, &w, &.{ 1, 1 }));
    var lone = try Cap.init(a, &.{-3}, &.{0});
    defer lone.deinit();
    try lone.verify(&.{-3}, &.{0});
    try lone.switched(1, 0, &.{});
}

test "B.6 reverse inclusion increments telescope even with ties and negative scores" {
    const t = std.testing;
    const a = t.allocator;
    const K = @import("algebra.zig").PrimeField(3);
    var v = try @import("matrix.zig").Matrix(K).fromSlice(a, 2, 4, &.{ K.one, K.zero, K.one, K.one, K.zero, K.one, K.zero, K.one });
    defer v.deinit();
    var b = try exterior.Bases.init(K, a, v);
    defer b.deinit();
    const w = [_]f64{ 10, -2, 10, -5 };
    var c = try exterior.greedy.Certificate.build(K, a, v, &w);
    defer c.deinit();
    var total: f64 = 0;
    for (1..16) |mask| {
        var subset: [4]usize = undefined;
        var n: usize = 0;
        for (0..4) |j| {
            if ((mask >> @intCast(j)) & 1 == 0) continue;
            subset[n] = j;
            n += 1;
        }
        total += try stage(b, &w, subset[0..n]);
    }
    try t.expectEqual(8.0, total);
    try t.expectEqual(total, c.value);
    try t.expectEqual(total, try byLevels(c));
    try t.expectEqual(total, try b.maximum(&w));
    c.levels[0].weight = -2;
    try t.expectError(error.InvalidCertificate, byLevels(c));
}
