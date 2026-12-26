//! Tile streams in word-major, stage-minor order. Work and storage use
//! occupied records, even when a stage has enormous unused padded lists.
const std = @import("std");
const Plan = @import("probe_plan.zig").Plan;
const colors = @import("probe_colors.zig");
const Allocator = std.mem.Allocator;
const Set = std.AutoHashMap(usize, void);
pub const Pair = struct { src: usize, dst: usize };

fn distinct(set: *Set, i: usize) !void {
    if ((try set.getOrPut(i)).found_existing) return error.DuplicatePosition;
}

fn endpoints(a: Allocator, plan: Plan, pairs: []const Pair) !void {
    if (pairs.len > plan.n) return error.InvalidShape;
    var sources = Set.init(a);
    defer sources.deinit();
    var targets = Set.init(a);
    defer targets.deinit();
    for (pairs) |pair| {
        if (pair.src >= plan.n or pair.dst >= plan.n) return error.InvalidIndex;
        try distinct(&sources, pair.src);
        try distinct(&targets, pair.dst);
    }
}

pub const Route = struct {
    /// Plan and advice are borrowed only during construction. The output
    /// never stores an interior pointer into either of them.
    words: []const Pair,
    tiles: []const Pair,
    stats: []const colors.Stats,

    /// The i-th input is sent to permutation[i].
    pub fn init(a: Allocator, p: Plan, permutation: []const usize) !Route {
        if (permutation.len != p.n) return error.InvalidShape;
        const pairs = try a.alloc(Pair, p.n);
        defer a.free(pairs);
        for (pairs, permutation, 0..) |*pair, y, i| pair.* = .{ .src = i, .dst = y };
        if (p.mode == .small) return partial(a, p, pairs, null);
        var r = try colors.Advice.cyclic(a, p.depth);
        defer r.deinit(a);
        return partial(a, p, pairs, r);
    }

    /// Matching on a subset of the words. This also permits checking
    /// a sparse collection of routed paths on large ambient lists.
    pub fn partial(a: Allocator, p: Plan, pairs: []const Pair, advice: ?colors.Advice) !Route {
        try endpoints(a, p, pairs);
        if (p.mode == .paper) {
            const r = advice orelse return error.MissingAdvice;
            try r.validate();
            if (r.shape.colors != p.colors) return error.InvalidShape;
        }
        const words = try a.dupe(Pair, pairs);
        errdefer a.free(words);
        const tiles = try a.alloc(Pair, pairs.len * p.stages.len);
        errdefer a.free(tiles);
        const stats = try a.alloc(colors.Stats, p.levels);
        errdefer a.free(stats);
        @memset(stats, .{});
        const next = try a.dupe(Pair, pairs);
        defer a.free(next);
        for (0..p.levels) |j| {
            const back = p.stages.len - 1 - j;
            const enter = p.stages[j];
            const leave = p.stages[back];
            if (p.mode == .small) {
                for (next, 0..) |e, i| {
                    const base = i * p.stages.len;
                    const left = enter.first + e.src;
                    const right = leave.first + e.dst;
                    tiles[base + j] = .{ .src = left, .dst = left };
                    tiles[base + back] = .{ .src = right, .dst = right };
                }
                continue;
            }
            var painter = colors.Painter.init(a, advice.?);
            defer painter.deinit();
            for (next, 0..) |*e, i| {
                const c = try painter.pick(e.src, e.dst);
                const left = enter.first + e.src / p.block * enter.width + c.color * p.quota + c.left;
                const right = leave.first + e.dst / p.block * leave.width + c.color * p.quota + c.right;
                const base = i * p.stages.len;
                tiles[base + j] = .{ .src = try p.padded(enter, e.src), .dst = left };
                tiles[base + back] = .{ .src = right, .dst = try p.padded(leave, e.dst) };
                e.* = .{ .src = try p.inward(enter, left), .dst = try p.inward(leave, right) };
            }
            stats[j] = painter.stats;
            if (!painter.stats.paid(painter.advice.shape)) return error.ScanBudgetExceeded;
        }
        const center = p.stages[p.levels];
        for (next, 0..) |e, i| tiles[i * p.stages.len + p.levels] = .{
            .src = try p.padded(center, e.src),
            .dst = try p.padded(center, e.dst),
        };
        return .{ .words = words, .tiles = tiles, .stats = stats };
    }

    pub fn deinit(r: *Route, a: Allocator) void {
        a.free(r.words);
        a.free(r.tiles);
        a.free(r.stats);
        r.* = undefined;
    }

    /// Check a potentially untrusted stream against the fixed cable
    /// relation. Unoccupied capacity is never enumerated.
    pub fn validate(r: Route, a: Allocator, p: Plan) !void {
        try endpoints(a, p, r.words);
        if (r.tiles.len != r.words.len * p.stages.len or r.stats.len != p.levels) return error.InvalidShape;
        var sources = Set.init(a);
        defer sources.deinit();
        var targets = Set.init(a);
        defer targets.deinit();
        for (p.stages, 0..) |stage, j| {
            sources.clearRetainingCapacity();
            targets.clearRetainingCapacity();
            for (r.words, 0..) |pair, i| {
                const id = i * p.stages.len + j;
                const tile = r.tiles[id];
                if (!stage.same(tile.src, tile.dst)) return error.CrossGroup;
                try distinct(&sources, tile.src);
                try distinct(&targets, tile.dst);
                const expected = if (j == 0) try p.start(pair.src) else try p.next(j - 1, r.tiles[id - 1].dst) orelse return error.BrokenCable;
                if (tile.src != expected) return error.BrokenCable;
                if (j == p.stages.len - 1 and tile.dst != try p.finish(pair.dst)) return error.BrokenCable;
            }
        }
    }

    pub fn validateAll(r: Route, a: Allocator, p: Plan) !void {
        if (r.words.len != p.n) return error.IncompleteMatching;
        for (r.words, 0..) |pair, i| if (pair.src != i) return error.OutOfOrder;
        try r.validate(a, p);
    }
};

test "fixed subdivision joins labels on both sides of a colored matching" {
    const t = std.testing;
    const a = t.allocator;
    var p = try Plan.init(a, 18, 1, .paper);
    defer p.deinit(a);
    const labels = [_]Pair{ .{ .src = 0, .dst = p.n - 1 }, .{ .src = 1, .dst = 2 }, .{ .src = 10000, .dst = 3 }, .{ .src = 2, .dst = 0 } };
    var palette = try colors.Advice.cyclic(a, p.depth);
    defer palette.deinit(a);
    var r = try Route.partial(a, p, &labels, palette);
    defer r.deinit(a);
    try r.validate(a, p);
    try t.expectError(error.IncompleteMatching, r.validateAll(a, p));
    try t.expectEqual(1024, r.tiles[0].dst);
    try t.expectEqual(0, r.tiles[19].dst);
    try t.expectEqual(1, r.tiles[57].dst);
    for (r.stats) |stats| try t.expectEqual(labels.len, stats.records);
    const corrupt = try a.dupe(Pair, r.tiles);
    defer a.free(corrupt);
    var fake = r;
    fake.tiles = corrupt;
    corrupt[1].src += 1;
    try t.expectError(error.BrokenCable, fake.validate(a, p));
    @memcpy(corrupt, r.tiles);
    corrupt[19].dst = corrupt[0].dst;
    try t.expectError(error.DuplicatePosition, fake.validate(a, p));
}

test "full collision-free permutations and invalid tags" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]@import("probe_plan.zig").Mode{ .paper, .small }) |mode| {
        var p = try Plan.init(a, 2, 1, mode);
        defer p.deinit(a);
        var r = try Route.init(a, p, &.{ 1, 3, 2, 0 });
        defer r.deinit(a);
        try r.validateAll(a, p);
        try t.expectError(error.DuplicatePosition, Route.init(a, p, &.{ 1, 3, 2, 2 }));
        try t.expectError(error.InvalidIndex, Route.init(a, p, &.{ 1, 4, 2, 0 }));
    }
}

fn routeAlloc(a: Allocator) !void {
    var p = try Plan.init(a, 1, 1, .paper);
    defer p.deinit(a);
    var r = try Route.init(a, p, &.{ 1, 0 });
    defer r.deinit(a);
    try r.validateAll(a, p);
}
test "all routing allocations are released on failure" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, routeAlloc, .{});
}
