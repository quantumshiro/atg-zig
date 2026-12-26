//! Finite subsets, binomial counts and word types.
const std = @import("std");
const math = std.math;

pub fn binomial(n: usize, k: usize) !usize {
    if (k > n) return 0;
    const t = @min(k, n - k);
    var c: usize = 1;
    for (0..t) |i| {
        const x = @divExact(@as(u128, c) * (n - i), i + 1);
        c = math.cast(usize, x) orelse return error.Overflow;
    }
    return c;
}

pub fn logBinomial(n: usize, k: usize) !f64 {
    if (k > n) return error.InvalidParameter;
    var s: f64 = 0;
    for (0..@min(k, n - k)) |i| s += @log(@as(f64, @floatFromInt(n - i)) / @as(f64, @floatFromInt(i + 1)));
    return s;
}

/// Multinomial number of words of a prescribed type (Corollary 4.1).
pub fn multinomial(counts: []const usize) !usize {
    var n: usize = 0;
    var r: usize = 1;
    for (counts) |k| {
        n = try math.add(usize, n, k);
        r = try math.mul(usize, r, try binomial(n, k));
    }
    return r;
}

/// The i-th increasing k-subset of 0..n in lexicographic order.
pub fn subset(n: usize, i: usize, out: []usize) !void {
    if (i >= try binomial(n, out.len)) return error.InvalidIndex;
    var j = i;
    var x: usize = 0;
    for (out, 0..) |*v, k| {
        while (true) : (x += 1) {
            const size = try binomial(n - x - 1, out.len - k - 1);
            if (j < size) break;
            j -= size;
        }
        v.* = x;
        x += 1;
    }
}
/// Inverse of subset. The hockey-stick identity skips a whole run of
/// candidates at once, even when the ambient set is large.
pub fn subsetIndex(n: usize, xs: []const usize) !usize {
    if (xs.len > n) return error.InvalidIndex;
    var lo: usize = 0;
    var rank: usize = 0;
    for (xs, 0..) |x, k| {
        if (x < lo or x >= n) return error.InvalidIndex;
        const left = xs.len - k;
        rank = try math.add(usize, rank, try binomial(n - lo, left) - try binomial(n - x, left));
        lo = x + 1;
    }
    return rank;
}
/// Update an increasing subset in place. False at the last one.
pub fn nextSubset(n: usize, xs: []usize) bool {
    var i = xs.len;
    while (i > 0) {
        i -= 1;
        if (xs[i] == n - xs.len + i) continue;
        xs[i] += 1;
        for (xs[i + 1 ..], i + 1..) |*v, j| v.* = xs[i] + (j - i);
        return true;
    }
    return false;
}

test "subset enumeration and multinomial types" {
    const t = std.testing;
    try t.expectEqual(90, try multinomial(&.{ 2, 2, 2 }));
    try t.expectError(error.Overflow, binomial(200, 100));
    var expected: [4]usize = .{ 0, 1, 2, 3 };
    var out: [4]usize = undefined;
    for (0..70) |i| {
        try subset(8, i, &out);
        try t.expectEqual(i, try subsetIndex(8, &out));
        try t.expectEqualSlices(usize, &expected, &out);
        try t.expectEqual(i != 69, nextSubset(8, &expected));
    }
}

test "a lexicographic successor near the largest usize does not overflow at the pivot" {
    const n = math.maxInt(usize);
    var xs = [_]usize{ 0, 1, n - 3, n - 1 };
    try std.testing.expect(nextSubset(n, &xs));
    try std.testing.expectEqualSlices(usize, &.{ 0, 1, n - 2, n - 1 }, &xs);
    var last = [_]usize{ n - 4, n - 3, n - 2, n - 1 };
    try std.testing.expect(!nextSubset(n, &last));
    try std.testing.expectEqualSlices(usize, &.{ n - 4, n - 3, n - 2, n - 1 }, &last);
}
