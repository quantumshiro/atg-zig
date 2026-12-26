//! Tagged word calls, deterministic sorting and route verification (§§9–15).
const std = @import("std");
const math = std.math;
const layout = @import("layout.zig");
const Allocator = std.mem.Allocator;

pub const Tag = struct {
    height: u8,
    width: usize,
    pub fn len(t: Tag) !usize {
        if (t.height == 0 or t.height >= @bitSizeOf(usize) or t.width == 0) return error.InvalidShape;
        return @as(usize, 1) << @intCast(t.height);
    }
    pub fn volume(t: Tag) !usize {
        return math.mul(usize, try t.len(), t.width);
    }
    /// Addresses are output-to-input. Disabled calls require the canonical
    /// all-zero data and identity addresses, with no free routing choice.
    pub fn accepts(t: Tag, a: Allocator, inputs: []const u128, outputs: []const u128, addresses: []const usize, enabled: bool) !bool {
        const n = try t.len();
        if (t.width > 128 or inputs.len != n or outputs.len != n or addresses.len != n) return error.InvalidShape;
        const seen = try a.alloc(bool, n);
        defer a.free(seen);
        @memset(seen, false);
        for (addresses, outputs, 0..) |j, x, i| {
            if (j >= n or seen[j] or x != inputs[j]) return false;
            if (!enabled and (j != i or x != 0)) return false;
            if (t.width < 128 and (x >> @intCast(t.width)) != 0) return false;
            seen[j] = true;
        }
        return true;
    }
    /// Arbitrary word widths, with consecutive words and MSB-first tags.
    pub fn acceptsBits(t: Tag, a: Allocator, inputs: []const u1, outputs: []const u1, tags: []const u1, enabled: bool) !bool {
        const n = try t.len();
        const size = try t.volume();
        if (inputs.len != size or outputs.len != size or tags.len != try math.mul(usize, n, t.height)) return error.InvalidShape;
        const seen = try a.alloc(bool, n);
        defer a.free(seen);
        @memset(seen, false);
        for (0..n) |i| {
            var address: usize = 0;
            for (tags[i * t.height ..][0..t.height]) |b| address = (address << 1) | b;
            if (seen[address] or (!enabled and address != i)) return false;
            seen[address] = true;
            for (inputs[address * t.width ..][0..t.width], outputs[i * t.width ..][0..t.width]) |x, y| {
                if (x != y or (!enabled and y != 0)) return false;
            }
        }
        return true;
    }
};

/// Constructive finite implementation of shorter permutation calls. Each
/// layer is a disjoint collection of height-one Tag calls on a fixed pairing.
/// Uses a Beneš network with 2g−1 layers, without any cube-exclusion oracle.
pub const Route = struct {
    allocator: Allocator,
    n: usize,
    height: usize,
    switches: []bool,

    pub fn layers(r: Route) usize {
        return 2 * r.height - 1;
    }
    pub fn deinit(r: *Route) void {
        r.allocator.free(r.switches);
        r.* = undefined;
    }
    pub fn init(a: Allocator, tags: []const usize) !Route {
        if (tags.len < 2 or !math.isPowerOfTwo(tags.len)) return error.InvalidShape;
        const m = try layout.mask(a, tags.len, tags);
        a.free(m);
        const g: usize = math.log2_int(usize, tags.len);
        const switches = try a.alloc(bool, try math.mul(usize, tags.len / 2, 2 * g - 1));
        errdefer a.free(switches);
        @memset(switches, false);
        const result = Route{ .allocator = a, .n = tags.len, .height = g, .switches = switches };
        try result.compile(tags, 0, 0);
        return result;
    }
    fn put(r: Route, layer: usize, local: usize, offset: usize, stride: usize, swap: bool) void {
        r.switches[layer * (r.n / 2) + offset + stride * local] = swap;
    }
    fn compile(r: Route, tags: []const usize, depth: usize, offset: usize) error{ OutOfMemory, InvalidPermutation }!void {
        const n = tags.len;
        const stride = @as(usize, 1) << @intCast(depth);
        if (n == 2) {
            r.put(depth, 0, offset, stride, tags[0] == 1);
            return;
        }
        // The demand edges on paired input/output switches form even cycles.
        // Alternate colors around each cycle to split into two permutations.
        const inv = try r.allocator.alloc(usize, n);
        defer r.allocator.free(inv);
        for (tags, 0..) |i, j| inv[i] = j;
        const color = try r.allocator.alloc(u8, n);
        defer r.allocator.free(color);
        @memset(color, 2);
        for (0..n) |first| {
            if (color[first] < 2) continue;
            var j = first;
            while (color[j] == 2) {
                color[j] = 0;
                color[j ^ 1] = 1;
                j = inv[tags[j ^ 1] ^ 1];
            }
            if (j != first) return error.InvalidPermutation;
        }
        const next = try r.allocator.alloc(usize, n);
        defer r.allocator.free(next);
        for (tags, color, 0..) |i, c, j| {
            if (j & 1 == 0) r.put(r.layers() - 1 - depth, j / 2, offset, stride, c != 0);
            if (i & 1 == 0) r.put(depth, i / 2, offset, stride, c != 0);
            next[@as(usize, c) * (n / 2) + j / 2] = i / 2;
        }
        try r.compile(next[0 .. n / 2], depth + 1, offset);
        try r.compile(next[n / 2 ..], depth + 1, offset + stride);
    }
    pub fn apply(r: Route, comptime T: type, values: []T) !void {
        if (values.len != r.n) return error.InvalidShape;
        for (0..r.layers()) |layer| {
            const bit = @min(layer, r.layers() - 1 - layer);
            const stride = @as(usize, 1) << @intCast(bit);
            for (0..r.n / 2) |j| {
                if (!r.switches[layer * (r.n / 2) + j]) continue;
                const i = (j / stride) * 2 * stride + j % stride;
                std.mem.swap(T, &values[i], &values[i + stride]);
            }
        }
    }
};

/// Stable bitonic network with sentinel padding. Tie-breaking by original
/// position makes the trace deterministic for repeated keys.
pub fn sort(comptime T: type, a: Allocator, xs: []T, comptime less: fn (T, T) bool) !void {
    if (xs.len < 2) return;
    const n = try math.ceilPowerOfTwo(usize, xs.len);
    const ids = try a.alloc(usize, n);
    defer a.free(ids);
    for (ids, 0..) |*v, i| v.* = i;
    var k: usize = 2;
    while (true) {
        var stride = k / 2;
        while (stride != 0) : (stride /= 2) {
            for (0..n) |i| {
                const j = i ^ stride;
                if (j <= i) continue;
                const x = ids[i];
                const y = ids[j];
                const lt = if (x >= xs.len or y >= xs.len) x < y else less(xs[x], xs[y]) or (!less(xs[y], xs[x]) and x < y);
                if (lt != (i & k == 0)) std.mem.swap(usize, &ids[i], &ids[j]);
            }
        }
        if (k == n) break;
        k *= 2;
    }
    const original = try a.dupe(T, xs);
    defer a.free(original);
    for (xs, ids[0..xs.len]) |*x, i| x.* = original[i];
}

pub const Access = struct {
    address: usize,
    time: usize,
    before: u128,
    after: u128,
    write: bool,
    fn earlier(x: Access, y: Access) bool {
        return x.address < y.address or (x.address == y.address and x.time < y.time);
    }
};

/// Accept precisely the memory-consistent chronological traces. Processor
/// transition checks can be supplied separately by the calling program.
pub fn memoryTrace(a: Allocator, initial: []const u128, capacity: usize, trace: []const Access) !bool {
    if (initial.len > capacity) return error.InvalidShape;
    for (trace, 0..) |v, i| {
        if (v.time != i or v.address >= capacity or (!v.write and v.before != v.after)) return false;
    }
    const records = try a.dupe(Access, trace);
    defer a.free(records);
    if (records.len < 16) {
        try sort(Access, a, records, Access.earlier);
    } else {
        const h = math.log2_int_ceil(usize, records.len);
        const b = @max(4, (h + 2) / 3);
        _ = try @import("columnsort.zig").sort(Access, a, records, @as(usize, 1) << @intCast(b), Access.earlier);
    }
    for (records, 0..) |v, i| {
        const start = if (v.address < initial.len) initial[v.address] else 0;
        const prev = if (i == 0 or records[i - 1].address != v.address) start else records[i - 1].after;
        if (v.before != prev) return false;
    }
    return true;
}

/// Deterministically match active inputs to distinct permitted outputs
/// (Lemma 10.2 for supplied adjacency lists). Null means inactive.
pub fn compact(a: Allocator, neighbors: []const []const usize, active: []const bool, outputs: usize) ![]?usize {
    if (neighbors.len != active.len) return error.InvalidShape;
    for (neighbors) |list| for (list) |j| {
        if (j >= outputs) return error.InvalidIndex;
    };
    const assigned = try a.alloc(?usize, active.len);
    errdefer a.free(assigned);
    @memset(assigned, null);
    const owner = try a.alloc(?usize, outputs);
    defer a.free(owner);
    @memset(owner, null);
    const via = try a.alloc(?usize, outputs);
    defer a.free(via);
    const queue = try a.alloc(usize, active.len);
    defer a.free(queue);
    for (active, 0..) |on, start| {
        if (!on) continue;
        @memset(via, null);
        var head: usize = 0;
        var tail: usize = 1;
        queue[0] = start;
        const goal = search: while (head < tail) : (head += 1) {
            const i = queue[head];
            for (neighbors[i]) |j| {
                if (via[j] != null) continue;
                via[j] = i;
                if (owner[j]) |u| {
                    queue[tail] = u;
                    tail += 1;
                } else break :search j;
            }
        } else return error.NoMatching;
        var cursor: ?usize = goal;
        while (cursor) |j| {
            const i = via[j].?;
            cursor = assigned[i];
            owner[j] = i;
            assigned[i] = j;
        }
    }
    return assigned;
}

test "tagged routing including inactive convention and invalid tags" {
    const t = std.testing;
    const tag = Tag{ .height = 2, .width = 3 };
    try t.expectEqual(12, try tag.volume());
    try t.expect(try tag.accepts(t.allocator, &.{ 3, 2, 1, 0 }, &.{ 1, 2, 3, 0 }, &.{ 2, 1, 0, 3 }, true));
    try t.expect(!try tag.accepts(t.allocator, &.{ 3, 2, 1, 0 }, &.{ 1, 2, 3, 0 }, &.{ 2, 1, 0, 3 }, false));
    const zeros = &[_]u128{ 0, 0, 0, 0 };
    try t.expect(try tag.accepts(t.allocator, zeros, zeros, &.{ 0, 1, 2, 3 }, false));
    try t.expect(!try tag.accepts(t.allocator, zeros, zeros, &.{ 1, 1, 2, 3 }, true));
    try t.expect(!try tag.accepts(t.allocator, &.{ 8, 0, 0, 0 }, &.{ 8, 0, 0, 0 }, &.{ 0, 1, 2, 3 }, true));
}

test "short permutation calls reconstruct random complete permutations" {
    const a = std.testing.allocator;
    var rng = std.Random.DefaultPrng.init(0x47);
    for (1..10) |height| {
        const n = @as(usize, 1) << @intCast(height);
        const tags = try a.alloc(usize, n);
        defer a.free(tags);
        const input = try a.alloc(usize, n);
        defer a.free(input);
        for (tags, 0..) |*v, i| v.* = i;
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        for (0..20) |_| {
            for (input, 0..) |*v, i| v.* = i;
            rng.random().shuffle(usize, tags);
            var route = try Route.init(arena.allocator(), tags);
            defer route.deinit();
            try route.apply(usize, input);
            try std.testing.expectEqualSlices(usize, tags, input);
        }
    }
}

test "time-ordered memory checking with non-power-of-two sorting" {
    const a = std.testing.allocator;
    var trace = [_]Access{
        .{ .time = 0, .address = 2, .before = 0, .after = 4, .write = true },
        .{ .time = 1, .address = 0, .before = 6, .after = 6, .write = false },
        .{ .time = 2, .address = 2, .before = 4, .after = 4, .write = false },
    };
    try std.testing.expect(try memoryTrace(a, &.{6}, 3, &trace));
    trace[2].before = 0;
    trace[2].after = 0;
    try std.testing.expect(!try memoryTrace(a, &.{6}, 3, &trace));
}
test "compaction needs an augmenting path" {
    const a = std.testing.allocator;
    const slots = try compact(a, &.{ &.{ 0, 1 }, &.{0}, &.{} }, &.{ true, true, false }, 4);
    defer a.free(slots);
    try std.testing.expectEqualSlices(?usize, &.{ 1, 0, null }, slots);
    try std.testing.expectError(error.NoMatching, compact(a, &.{ &.{0}, &.{0} }, &.{ true, true }, 4));
}

test "long memory history uses lifted stable sorting and detects a stale read" {
    const a = std.testing.allocator;
    var values: [17]u128 = @splat(0);
    var trace: [311]Access = undefined;
    for (&trace, 0..) |*v, i| {
        const j = (i * 67) % values.len;
        const write = (i % 5 == 0);
        const next = if (write) i + 1 else values[j];
        v.* = .{ .address = j, .time = i, .before = values[j], .after = next, .write = write };
        values[j] = next;
    }
    try std.testing.expect(try memoryTrace(a, &.{}, 17, &trace));
    trace[289].before += 1;
    trace[289].after += 1;
    try std.testing.expect(!try memoryTrace(a, &.{}, 17, &trace));
}
