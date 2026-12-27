//! Simultaneous cyclic balancing with ρ = 1/L, as in §15.
//! Rows use the exact integer keys of AtgCheck.Feedback.Balance.bin.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const routing = @import("routing.zig");

/// Zero is its own class. Nonzero keys contain the dyadic octave
/// and floor(xL/2^octave), which can be one bit wider than L.
pub fn bin(x: usize, L: usize) !u128 {
    if (L == 0) return error.InvalidParameter;
    if (x == 0) return 0;
    const k = math.log2_int(usize, x);
    return (@as(u128, k) + 1) << 65 | ((@as(u128, x) * L) >> k);
}

const Entry = struct {
    key: []const u128,
    index: usize,
    fn earlier(a: Entry, b: Entry) bool {
        return switch (std.mem.order(u128, a.key, b.key)) {
            .lt => true,
            .gt => false,
            .eq => a.index < b.index,
        };
    }
};

pub const Assignment = struct {
    allocator: A,
    owners: []usize,
    /// Worker-major, preserving the coordinate order in the input table.
    loads: []usize,
    totals: []u128,
    largest: []usize,
    groups: usize,
    denominator: usize,

    pub fn deinit(s: *Assignment) void {
        s.allocator.free(s.owners);
        s.allocator.free(s.loads);
        s.allocator.free(s.totals);
        s.allocator.free(s.largest);
        s.* = undefined;
    }

    /// |load - mean| ≤ mean/L + slack for every factor and coordinate.
    /// Null slack uses (occupied joint bins) times the largest job.
    pub fn fair(s: Assignment, slack: ?usize) !void {
        const d = s.totals.len;
        if (s.denominator == 0 or d == 0 or s.loads.len == 0 or s.loads.len % d != 0 or s.largest.len != d)
            return error.InvalidShape;
        const factors = s.loads.len / d;
        for (s.loads, 0..) |x, j| {
            const i = j % d;
            const z = @as(u128, x) * factors;
            const total = s.totals[i];
            const delta = if (z > total) z - total else total - z;
            const additive: u128 = slack orelse @as(u128, s.groups) * s.largest[i];
            if (@as(u320, delta) * s.denominator > total + @as(u320, additive) * s.denominator * factors)
                return error.Unbalanced;
        }
    }

    pub fn verify(s: Assignment, a: A, table: []const usize, dimensions: usize, factors: usize, L: usize) !void {
        var t = try allocate(a, table, dimensions, factors, L);
        defer t.deinit();
        if (s.denominator != L or s.groups != t.groups or !std.mem.eql(usize, s.owners, t.owners) or
            !std.mem.eql(usize, s.loads, t.loads) or !std.mem.eql(u128, s.totals, t.totals) or
            !std.mem.eql(usize, s.largest, t.largest)) return error.InvalidAssignment;
    }
};

/// Row-major nonnegative loads. Stable bitonic sorting fixes the order
/// and avoids a quadratic scan through previously encountered jobs.
pub fn allocate(a: A, table: []const usize, dimensions: usize, factors: usize, L: usize) !Assignment {
    if (L == 0 or factors == 0 or dimensions == 0 or table.len % dimensions != 0) return error.InvalidDimension;
    const n = table.len / dimensions;
    const keys = try a.alloc(u128, table.len);
    defer a.free(keys);
    const ranked = try a.alloc(Entry, n);
    defer a.free(ranked);
    const owners = try a.alloc(usize, n);
    errdefer a.free(owners);
    const loads = try a.alloc(usize, try math.mul(usize, factors, dimensions));
    errdefer a.free(loads);
    const totals = try a.alloc(u128, dimensions);
    errdefer a.free(totals);
    const largest = try a.alloc(usize, dimensions);
    errdefer a.free(largest);
    @memset(loads, 0);
    @memset(totals, 0);
    @memset(largest, 0);
    for (keys, table, 0..) |*k, x, j| {
        k.* = try bin(x, L);
        const i = j % dimensions;
        largest[i] = @max(largest[i], x);
        totals[i] += x;
    }
    for (ranked, 0..) |*e, i| e.* = .{ .index = i, .key = keys[i * dimensions ..][0..dimensions] };
    try routing.sort(Entry, a, ranked, Entry.earlier);
    var groups: usize = 0;
    var next: usize = 0;
    for (ranked, 0..) |e, k| {
        if (k == 0 or !std.mem.eql(u128, e.key, ranked[k - 1].key)) {
            groups += 1;
            next = 0;
        }
        owners[e.index] = next;
        const row = table[e.index * dimensions ..][0..dimensions];
        for (loads[next * dimensions ..][0..dimensions], row) |*v, x| v.* = try math.add(usize, v.*, x);
        next = (next + 1) % factors;
    }
    const result = Assignment{ .allocator = a, .owners = owners, .loads = loads, .totals = totals, .largest = largest, .groups = groups, .denominator = L };
    try result.fair(null);
    return result;
}

/// Assign whole intervals to new owners, leaving the jobs in place.
/// Exactly |old load - target| intervals move at each endpoint.
pub fn restore(a: A, old: []const usize, factors: usize) ![]usize {
    if (factors == 0 or old.len % factors != 0) return error.UnevenRails;
    const target = old.len / factors;
    const loads = try a.alloc(usize, factors);
    defer a.free(loads);
    @memset(loads, 0);
    for (old) |v| {
        if (v >= factors) return error.InvalidIndex;
        loads[v] += 1;
    }
    const initial = try a.dupe(usize, loads);
    defer a.free(initial);
    const moved = try a.alloc(usize, factors);
    defer a.free(moved);
    @memset(moved, 0);
    const output = try a.dupe(usize, old);
    errdefer a.free(output);
    var dest: usize = 0;
    for (old, output) |v, *new| {
        if (loads[v] <= target) continue;
        while (dest < factors and loads[dest] >= target) dest += 1;
        if (dest == factors) return error.UnevenRails;
        new.* = dest;
        loads[v] -= 1;
        loads[dest] += 1;
        moved[v] += 1;
        moved[dest] += 1;
    }
    for (loads, initial, moved) |z, x, m| {
        if (z != target or m != @max(x, target) - @min(x, target)) return error.InvalidAssignment;
    }
    return output;
}

test "simultaneous integer buckets and exact rail restoration" {
    const t = std.testing;
    const a = t.allocator;
    const rows = [_]usize{ 16, 1, 17, 1, 19, 1, 20, 1, 20, 1, 8, 0 };
    var s = try allocate(a, &rows, 2, 2, 4);
    defer s.deinit();
    try s.verify(a, &rows, 2, 2, 4);
    try t.expectEqual(3, s.groups);
    try t.expectEqualSlices(usize, &.{ 0, 1, 0, 0, 1, 0 }, s.owners);
    try t.expectError(error.Unbalanced, s.fair(0));
    const after = try restore(a, &.{ 1, 1, 1, 1, 2, 2 }, 3);
    defer a.free(after);
    try t.expectEqualSlices(usize, &.{ 0, 0, 1, 1, 2, 2 }, after);
    const top = math.maxInt(usize);
    try t.expect(try bin(top, top) != try bin(top - 1, top));
    try t.expectError(error.InvalidParameter, bin(1, 0));
    s.owners[0] = 1;
    try t.expectError(error.InvalidAssignment, s.verify(a, &rows, 2, 2, 4));
}
