//! Maximal matching on the graph pulled back to occupied tile slots.
//! Complete groups use a single queue per signed direction. Sparse
//! groups use a depth-first search of the supplied port order.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Plan = @import("probe_plan.zig").Plan;
const Joins = @import("probe_joins.zig").Joins;
const Route = @import("probe_route.zig").Route;
const Pair = @import("probe_route.zig").Pair;
const Key = struct { group: usize, mark: usize };
const Bucket = struct { head: usize, tail: usize, count: usize };
const Buckets = std.AutoHashMap(Key, Bucket);
const Lookup = std.AutoHashMap(usize, usize);
const none = std.math.maxInt(usize);

fn first(p: Plan, r: Route, i: usize) usize {
    const s = p.stages[i % p.stages.len];
    const x = r.tiles[i].src;
    return x - (x - s.first) % s.width;
}
fn connected(p: Plan, r: Route, j: Joins, x: usize, y: usize) bool {
    const stage = x % p.stages.len;
    const s = p.stages[stage];
    const base = first(p, r, x);
    if (first(p, r, y) != base) return false;
    const g = j.graph(p, stage);
    if (g == .complete) return true;
    std.debug.assert(s.contains(r.tiles[x].dst));
    return std.mem.indexOfScalar(usize, g.sparse.row(r.tiles[x].dst - base), r.tiles[y].src - base) != null;
}

pub const Packing = struct {
    length: usize,
    /// Consecutive chunks of length H₀. Entries are indices in Route.tiles.
    records: []const usize,

    pub fn count(z: Packing) usize {
        return z.records.len / z.length;
    }
    pub fn deinit(z: *Packing, a: Allocator) void {
        a.free(z.records);
        z.* = undefined;
    }
    pub fn probe(z: Packing, r: Route, i: usize) !Pair {
        if (z.length == 0 or i >= z.count()) return error.InvalidIndex;
        const chunk = z.records[i * z.length ..][0..z.length];
        const left = chunk[0];
        const right = chunk[chunk.len - 1];
        if (left >= r.tiles.len or right >= r.tiles.len) return error.InvalidIndex;
        return .{ .src = r.tiles[left].src, .dst = r.tiles[right].dst };
    }

    pub fn verify(z: Packing, a: Allocator, p: Plan, r: Route, j: Joins, marks: []const ?usize) !void {
        if (z.length == 0 or z.records.len % z.length != 0 or marks.len != r.tiles.len) return error.InvalidShape;
        try r.validate(a, p);
        try j.validate(p);
        const left = try a.dupe(?usize, marks);
        defer a.free(left);
        for (z.records, 0..) |x, i| {
            if (x >= marks.len) return error.InvalidIndex;
            const c = marks[x] orelse return error.Unmarked;
            if (left[x] == null) return error.ReusedTile;
            if (i % z.length != 0) {
                const y = z.records[i - 1];
                if (c != marks[y].?) return error.MarkChanged;
                if (!connected(p, r, j, y, x)) return error.MissingJoin;
            }
            left[x] = null;
        }
        var rest = try pack(a, p, r, j, left, z.length);
        defer rest.deinit(a);
        if (rest.count() != 0) return error.NotMaximal;
    }
};

pub fn select(a: Allocator, p: Plan, r: Route, j: Joins, marks: []const ?usize, length: usize) !Packing {
    if (length == 0 or r.tiles.len != marks.len) return error.InvalidShape;
    try r.validate(a, p);
    try j.validate(p);
    return pack(a, p, r, j, marks, length);
}

fn pack(a: Allocator, p: Plan, r: Route, j: Joins, marks: []const ?usize, h: usize) !Packing {
    if (h > r.words.len) return .{ .length = h, .records = try a.alloc(usize, 0) };
    const next = try a.alloc(usize, marks.len);
    defer a.free(next);
    @memset(next, none);
    var bins = Buckets.init(a);
    defer bins.deinit();
    var index = Lookup.init(a);
    defer index.deinit();
    for (marks, 0..) |value, i| {
        const c = value orelse continue;
        const e = try bins.getOrPut(.{ .group = first(p, r, i), .mark = c });
        if (e.found_existing) {
            next[e.value_ptr.tail] = i;
            e.value_ptr.tail = i;
            e.value_ptr.count += 1;
        } else e.value_ptr.* = .{ .head = i, .tail = i, .count = 1 };
        if (j.graph(p, i % p.stages.len) == .sparse) try index.put(r.tiles[i].src, i);
    }
    const used = try a.alloc(bool, marks.len);
    defer a.free(used);
    @memset(used, false);
    const path = try a.alloc(usize, h);
    defer a.free(path);
    const cursor = try a.alloc(usize, h);
    defer a.free(cursor);
    var result: std.ArrayList(usize) = .empty;
    errdefer result.deinit(a);
    for (marks, 0..) |value, i| {
        const c = value orelse continue;
        if (used[i]) continue;
        const base = first(p, r, i);
        const bin = bins.getPtr(.{ .group = base, .mark = c }).?;
        if (bin.count < h) continue;
        const g = j.graph(p, i % p.stages.len);
        if (g == .complete) {
            for (path) |*x| {
                x.* = bin.head;
                used[bin.head] = true;
                bin.head = next[bin.head];
            }
            bin.count -= h;
            try result.appendSlice(a, path);
            continue;
        }
        path[0] = i;
        cursor[0] = 0;
        used[i] = true;
        var depth: usize = 1;
        while (depth != 0) {
            if (depth == h) {
                bin.count -= h;
                try result.appendSlice(a, path);
                break;
            }
            const tile = r.tiles[path[depth - 1]];
            const row = g.sparse.row(tile.dst - base);
            const step = &cursor[depth - 1];
            if (step.* == row.len) {
                used[path[depth - 1]] = false;
                depth -= 1;
                continue;
            }
            const input = base + row[step.*];
            step.* += 1;
            const y = index.get(input) orelse continue;
            if (used[y] or marks[y] != value) continue;
            path[depth] = y;
            cursor[depth] = 0;
            used[y] = true;
            depth += 1;
        }
    }
    return .{ .length = h, .records = try result.toOwnedSlice(a) };
}

test "maximal complete groups use distinct slot occurrences and preserve marks" {
    const t = std.testing;
    const a = t.allocator;
    var p = try Plan.init(a, 2, 1, .small);
    defer p.deinit(a);
    var r = try Route.init(a, p, &.{ 1, 0, 3, 2 });
    defer r.deinit(a);
    var marks: [76]?usize = @splat(0);
    marks[0] = null;
    marks[2] = 2;
    var z = try select(a, p, r, .{}, &marks, 2);
    defer z.deinit(a);
    try t.expectEqual(36, z.count());
    try z.verify(a, p, r, .{}, &marks);
    var bad = z;
    bad.records = bad.records[2..];
    try t.expectError(error.NotMaximal, bad.verify(a, p, r, .{}, &marks));
    bad.records = &.{ 1, 1 };
    try t.expectError(error.ReusedTile, bad.verify(a, p, r, .{}, &marks));
    bad.records = &.{ 1, 3 };
    try t.expectError(error.MissingJoin, bad.verify(a, p, r, .{}, &marks));
}

test "sparse DFS backtracks and tests the correct direction of a join" {
    const t = std.testing;
    const a = t.allocator;
    var p = try Plan.init(a, 2, 1, .small);
    defer p.deinit(a);
    var r = try Route.init(a, p, &.{ 2, 0, 3, 1 });
    defer r.deinit(a);
    const j = Joins{ .outer = .{ .sparse = .{ .starts = &.{ 0, 2, 3, 4, 5 }, .targets = &.{ 1, 2, 0, 3, 1 } } } };
    var marks: [76]?usize = @splat(null);
    for (0..4) |i| marks[i * 19] = 1;
    var z = try select(a, p, r, j, &marks, 3);
    defer z.deinit(a);
    try t.expectEqualSlices(usize, &.{ 0, 38, 57 }, z.records);
    try z.verify(a, p, r, j, &marks);
    try t.expectEqualDeep(Pair{ .src = 0, .dst = 3 }, try z.probe(r, 0));
}
