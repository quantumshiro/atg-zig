//! Mixed-radix coordinates. The last site is the fastest moving index.
const std = @import("std");
const math = std.math;

pub fn size(dims: []const usize) !usize {
    var n: usize = 1;
    for (dims) |d| {
        if (d == 0) return error.InvalidDimension;
        n = try math.mul(usize, n, d);
    }
    return n;
}
pub fn encode(dims: []const usize, coords: []const usize) !usize {
    if (dims.len != coords.len) return error.InvalidShape;
    var index: usize = 0;
    for (dims, coords) |d, i| {
        if (i >= d) return error.InvalidIndex;
        index = try math.add(usize, try math.mul(usize, index, d), i);
    }
    return index;
}
pub fn decode(dims: []const usize, index: usize, coords: []usize) !void {
    if (dims.len != coords.len) return error.InvalidShape;
    var i = dims.len;
    var x = index;
    while (i > 0) {
        i -= 1;
        if (dims[i] == 0) return error.InvalidDimension;
        coords[i] = x % dims[i];
        x /= dims[i];
    }
    if (x != 0) return error.InvalidIndex;
}
pub fn contains(indices: []const usize, x: usize) bool {
    return std.mem.indexOfScalar(usize, indices, x) != null;
}
pub fn checkSet(limit: usize, indices: []const usize) !void {
    for (indices, 0..) |i, j| {
        if (i >= limit) return error.InvalidIndex;
        if (contains(indices[0..j], i)) return error.DuplicateIndex;
    }
}
pub fn permutation(n: usize, order: []const usize) !void {
    if (order.len != n) return error.InvalidShape;
    try checkSet(n, order);
}
pub fn mask(allocator: std.mem.Allocator, n: usize, indices: []const usize) ![]bool {
    const out = try allocator.alloc(bool, n);
    errdefer allocator.free(out);
    @memset(out, false);
    for (indices) |i| {
        if (i >= n) return error.InvalidIndex;
        if (out[i]) return error.DuplicateIndex;
        out[i] = true;
    }
    return out;
}
/// Fold coordinates within each group in increasing order of input site.
pub fn groupedShape(a: std.mem.Allocator, dims: []const usize, groups: []const usize, count: usize) ![]usize {
    if (dims.len != groups.len) return error.InvalidShape;
    const out = try a.alloc(usize, count);
    errdefer a.free(out);
    @memset(out, 1);
    for (dims, groups) |d, g| {
        if (g >= count) return error.InvalidIndex;
        if (d == 0) return error.InvalidDimension;
        out[g] = try math.mul(usize, out[g], d);
    }
    return out;
}

test "row-major mixed radix bijection" {
    const dims = &[_]usize{ 2, 1, 5, 3 };
    var c: [4]usize = undefined;
    for (0..try size(dims)) |i| {
        try decode(dims, i, &c);
        try std.testing.expectEqual(i, try encode(dims, &c));
    }
    try std.testing.expectError(error.InvalidIndex, decode(dims, 30, &c));
    try std.testing.expectError(error.Overflow, size(&.{ math.maxInt(usize), 2 }));
    try std.testing.expectError(error.DuplicateIndex, permutation(3, &.{ 1, 2, 1 }));
}
