//! Complete partial matchings to permutations within each §12 group.
//! Close each open chain by one edge. Unvisited slots are fixed points.
//! A physical row can be requested without allocating any other rows.
const std = @import("std");
const layout = @import("probe_plan.zig");
const route = @import("probe_route.zig");
const A = std.mem.Allocator;
const Map = std.AutoHashMap(usize, usize);
const t = std.testing;

pub const Limits = struct {
    tiles: usize = 1 << 22,
    stages: usize = 1 << 16,
};

/// Exact logarithmic range of group sizes, even when the total padded
/// allocation would exceed usize. W is the dyadic exponent of §13.
pub const Heights = struct {
    outer: u128,
    middle: u128,

    pub fn init(g: u64, W: u8) !Heights {
        const b = try layout.Blueprint.init(g, W);
        return .{ .outer = (try b.counts(0)).width, .middle = (try b.counts(b.levels)).width };
    }
    pub fn shorter(s: Heights, g: u64) bool {
        return @max(s.outer, s.middle) < g;
    }
};

pub const Network = struct {
    plan: layout.Plan,
    forward: Map,
    reverse: Map,
    occupied: usize,

    pub fn deinit(s: *Network) void {
        const a = s.forward.allocator;
        s.forward.deinit();
        s.reverse.deinit();
        s.plan.deinit(a);
        s.* = undefined;
    }

    fn put(s: *Network, x: usize, y: usize) !void {
        if (s.forward.contains(x) or s.reverse.contains(y)) return error.DuplicatePosition;
        try s.forward.put(x, y);
        try s.reverse.put(y, x);
    }

    /// Input-to-output coordinates. Complete a checked sparse route
    /// without retaining any references to the caller's tiles.
    pub fn complete(a: A, plan: layout.Plan, path: route.Route, cap: Limits) !Network {
        if (plan.stages.len > cap.stages or path.tiles.len > cap.tiles or
            try std.math.mul(usize, plan.stages.len, path.words.len) > cap.tiles) return error.TileLimit;
        try path.validate(a, plan);
        var out = Network{ .plan = plan, .forward = Map.init(a), .reverse = Map.init(a), .occupied = path.tiles.len };
        out.plan.stages = try a.dupe(layout.Stage, plan.stages);
        errdefer out.deinit();
        for (path.tiles) |p| try out.put(p.src, p.dst);
        for (path.tiles) |p| {
            if (out.reverse.contains(p.src)) continue;
            var end = p.dst;
            while (out.forward.get(end)) |next| end = next;
            try out.put(end, p.src);
        }
        try out.verify(a, path);
        return out;
    }

    /// Convert the output-to-input tags of routing.Tag into a physical
    /// switch schedule. Each group may include unused padded slots.
    pub fn compile(a: A, tags: []const usize, W: u8, mode: layout.Mode, cap: Limits) !Network {
        if (tags.len < 2 or !std.math.isPowerOfTwo(tags.len)) return error.InvalidShape;
        const g = std.math.log2_int(usize, tags.len);
        const b = try layout.Blueprint.init(g, W);
        if (b.moves > cap.stages or b.moves > cap.tiles / tags.len) return error.TileLimit;
        var plan = try layout.Plan.init(a, g, W, mode);
        defer plan.deinit(a);
        const perm = try a.alloc(usize, tags.len);
        defer a.free(perm);
        @memset(perm, tags.len);
        for (tags, 0..) |x, j| {
            if (x >= tags.len or perm[x] != tags.len) return error.InvalidPermutation;
            perm[x] = j;
        }
        var path = try route.Route.init(a, plan, perm);
        defer path.deinit(a);
        return complete(a, plan, path, cap);
    }

    pub fn verify(s: Network, a: A, path: route.Route) !void {
        try path.validate(a, s.plan);
        if (s.occupied != path.tiles.len or s.forward.count() != s.reverse.count()) return error.InvalidSwitch;
        for (path.tiles) |p| if ((s.forward.get(p.src) orelse return error.InvalidSwitch) != p.dst)
            return error.InvalidSwitch;
        var it = s.forward.iterator();
        while (it.next()) |e| {
            const src = e.key_ptr.*;
            const dst = e.value_ptr.*;
            if ((s.reverse.get(dst) orelse return error.InvalidSwitch) != src or !s.reverse.contains(src)) return error.InvalidSwitch;
            var low: usize = 0;
            var high = s.plan.stages.len;
            while (low < high) {
                const mid = low + (high - low) / 2;
                if (s.plan.stages[mid].first <= src) low = mid + 1 else high = mid;
            }
            if (low == 0 or !s.plan.stages[low - 1].same(src, dst)) return error.CrossGroup;
        }
    }

    /// Write a complete output-to-input permutation using group-local indices.
    pub fn tagsFor(s: Network, j: usize, group: usize, tags: []usize) !void {
        if (j >= s.plan.stages.len) return error.InvalidIndex;
        const stage = s.plan.stages[j];
        if (group >= stage.groups or tags.len != stage.width) return error.InvalidShape;
        const base = stage.first + stage.width * group;
        for (tags, 0..) |*at, k| {
            const src = s.reverse.get(base + k) orelse base + k;
            if (!stage.same(src, base + k)) return error.CrossGroup;
            at.* = src - base;
        }
    }

    /// Follow actual group permutations and fixed cables with no access
    /// to the original tags. Only live sources may be queried.
    pub fn destination(s: Network, i: usize) !usize {
        var x = try s.plan.start(i);
        for (s.plan.stages, 0..) |stage, j| {
            const dst = s.forward.get(x) orelse return error.BrokenCable;
            if (!stage.same(x, dst) or (s.reverse.get(dst) orelse return error.InvalidSwitch) != x) return error.InvalidSwitch;
            if (j + 1 == s.plan.stages.len) return try s.plan.old(stage, dst) orelse error.BrokenCable;
            x = try s.plan.next(j, dst) orelse return error.BrokenCable;
        }
        return error.BrokenCable;
    }

    /// Independent tagged-word check. Word width is arbitrary.
    pub fn accepts(s: Network, width: usize, input: []const u1, output: []const u1, tags: []const usize) !bool {
        if (width == 0 or tags.len != s.plan.n or input.len != try std.math.mul(usize, width, tags.len) or
            output.len != input.len or s.occupied != s.plan.tiles) return error.InvalidShape;
        for (0..s.plan.n) |i| {
            const dest = try s.destination(i);
            if (dest >= tags.len or tags[dest] != i or
                !std.mem.eql(u1, input[i * width ..][0..width], output[dest * width ..][0..width])) return false;
        }
        return true;
    }
};

test "group completion emits full permutations for sparse colored tiles" {
    const a = t.allocator;
    var plan = try layout.Plan.init(a, 18, 1, .paper);
    defer plan.deinit(a);
    var advice = try @import("probe_colors.zig").Advice.cyclic(a, plan.depth);
    defer advice.deinit(a);
    var path = try route.Route.partial(a, plan, &.{
        .{ .src = 7, .dst = plan.n - 1 }, .{ .src = 1024, .dst = 5 }, .{ .src = 2, .dst = 8193 },
    }, advice);
    defer path.deinit(a);
    var s = try Network.complete(a, plan, path, .{});
    defer s.deinit();
    for (path.words) |p| try t.expectEqual(p.dst, try s.destination(p.src));
    const tags = try a.alloc(usize, plan.stages[0].width);
    defer a.free(tags);
    try s.tagsFor(0, 0, tags);
    const seen = try a.alloc(bool, tags.len);
    defer a.free(seen);
    @memset(seen, false);
    for (tags) |i| {
        try t.expect(!seen[i]);
        seen[i] = true;
    }
    _ = s.reverse.remove(path.tiles[0].dst);
    try t.expectError(error.InvalidSwitch, s.verify(a, path));
}

test "group completion realizes every permutation on four words and rejects a changed entry" {
    const a = t.allocator;
    var order = [_]usize{ 0, 1, 2, 3 };
    const data = [_]u1{ 0, 0, 0, 1, 1, 0, 1, 1 };
    var count: usize = 0;
    for (0..24) |rank| {
        order = .{ 0, 1, 2, 3 };
        var index = rank;
        for (0..3) |j| {
            std.mem.swap(usize, &order[j], &order[j + index % (4 - j)]);
            index /= 4 - j;
        }
        var n = try Network.compile(a, &order, 1, .paper, .{});
        defer n.deinit();
        var out: [8]u1 = undefined;
        for (order, 0..) |src, i| @memcpy(out[2 * i ..][0..2], data[2 * src ..][0..2]);
        try t.expect(try n.accepts(2, &data, &out, &order));
        out[7] ^= 1;
        try t.expect(!try n.accepts(2, &data, &out, &order));
        count += 1;
    }
    try t.expectEqual(24, count);
    try t.expectError(error.InvalidPermutation, Network.compile(a, &.{ 1, 1 }, 1, .paper, .{}));
    try t.expectError(error.TileLimit, Network.compile(a, &order, 1, .paper, .{ .tiles = 75 }));
    try t.expect((try Heights.init(512, 2)).shorter(512));
    try t.expect(!(try Heights.init(4, 1)).shorter(4));
}
