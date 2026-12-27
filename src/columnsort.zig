//! Lemma 10.3. Lift a stable N-record sorter with four recursive passes.
//! Integer position is the final comparison key, even after a transpose.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;

pub const Shape = struct {
    columns: usize,
    rows: usize,

    /// n = 2^h, N = 2^b, s = 2^min(h−b, floor((h−1)/3)).
    /// The subproblem size r = n/s is at least N, a multiple of s,
    /// and at least 2s². Shifted windows therefore absorb all inversions.
    pub fn init(n: usize, base: usize) !Shape {
        if (base < 16 or !math.isPowerOfTwo(base) or n < base or !math.isPowerOfTwo(n)) return error.InvalidSize;
        const h = math.log2_int(usize, n);
        const b = math.log2_int(usize, base);
        const a = @min(h - b, (h - 1) / 3);
        return .{ .columns = @as(usize, 1) << a, .rows = n >> a };
    }
    pub fn transpose(s: Shape, i: usize) usize {
        return (i % s.columns) * s.rows + i / s.columns;
    }
    pub fn inverse(s: Shape, j: usize) usize {
        return (j % s.rows) * s.columns + j / s.rows;
    }
};

pub const Stats = struct {
    /// Counts are for the full network including padding.
    calls: u128,
    call_layers: u128,
    permuted: u128,
    positions: u128,
    depth: usize,
};

fn measure(n: usize, base: usize) !Stats {
    if (n == base) return .{ .calls = 1, .call_layers = 1, .permuted = 0, .positions = base, .depth = 0 };
    const shape = try Shape.init(n, base);
    const child = try measure(shape.rows, base);
    // Three full sorts and s−1 half-shifted windows. The unchanged
    // endpoint halves were sorted by the third pass.
    const k = @as(u128, 4) * shape.columns - 1;
    const permutations = child.permuted * k + 2 * @as(u128, n);
    const calls = child.calls * k;
    return .{ .calls = calls, .call_layers = 4 * child.call_layers, .permuted = permutations, .positions = permutations + calls * base, .depth = child.depth + 1 };
}

pub const Plan = struct {
    length: usize,
    base: usize,
    padded: usize,
    stats: Stats,

    pub fn init(length: usize, base: usize) !Plan {
        if (base < 16 or !math.isPowerOfTwo(base) or length < base) return error.InvalidSize;
        const n = try math.ceilPowerOfTwo(usize, length);
        return .{ .length = length, .base = base, .padded = n, .stats = try measure(n, base) };
    }

    pub fn verify(p: Plan) !void {
        if (!std.meta.eql(p, try init(p.length, p.base))) return error.InvalidPlan;
        // The polynomial estimate at padded binary heights, evaluated
        // as integers. The largest possible height fits in six bits.
        const h: u128 = math.log2_int(usize, p.padded);
        const b: u128 = math.log2_int(usize, p.base);
        const h8 = math.pow(u128, h, 8);
        const b8 = math.pow(u128, b, 8);
        if (p.stats.call_layers * b8 > 4 * h8 or
            p.stats.positions > 2 * @as(u128, p.padded) * p.stats.call_layers or
            p.stats.calls * p.base > @as(u128, p.padded) * p.stats.call_layers) return error.InvalidBound;
    }

    /// Run the fixed permutation schedule on one row per padded position.
    /// Each call receives a disjoint window within its layer. This is
    /// the common schedule used for values, witness tags and circuit wires.
    /// On failure the scratch rows may have been changed.
    pub fn visit(p: Plan, comptime Row: type, a: Allocator, rows: []Row, context: anytype, device: anytype) !void {
        try p.verify();
        if (rows.len != p.padded) return error.InvalidShape;
        const tmp = try a.alloc(Row, p.padded);
        defer a.free(tmp);
        try lift(Row, p.base, rows, tmp, context, device);
    }

    /// Each device call receives exactly base indices and the same
    /// immutable comparison context. It may return an error. The input
    /// remains unchanged on all failures, including a faulty device.
    pub fn run(p: Plan, comptime T: type, a: Allocator, records: []T, comptime less: fn (T, T) bool, device: anytype) !void {
        try p.verify();
        if (records.len != p.length) return error.InvalidShape;
        const ids = try a.alloc(usize, p.padded);
        defer a.free(ids);
        for (ids, 0..) |*v, i| v.* = i;
        const ctx = Order(T, less){ .data = records };
        try p.visit(usize, a, ids, ctx, device);
        for (ids, 0..) |v, i| {
            if (v >= p.padded or (i > 0 and !ctx.before(ids[i - 1], v))) return error.InvalidSort;
        }
        const old = try a.dupe(T, records);
        defer a.free(old);
        for (records, ids[0..records.len]) |*dst, i| dst.* = old[i];
    }
};

fn Order(comptime T: type, comptime less: fn (T, T) bool) type {
    return struct {
        data: []const T,
        pub fn before(c: @This(), i: usize, j: usize) bool {
            if (i >= c.data.len or j >= c.data.len) return i < j;
            return less(c.data[i], c.data[j]) or (!less(c.data[j], c.data[i]) and i < j);
        }
    };
}

fn lift(comptime Row: type, base: usize, ids: []Row, tmp: []Row, ctx: anytype, device: anytype) !void {
    if (ids.len == base) return device.sort(ids, ctx);
    const shape = try Shape.init(ids.len, base);
    const r = shape.rows;
    for (0..shape.columns) |i| try lift(Row, base, ids[i * r ..][0..r], tmp[0..r], ctx, device);
    for (ids, 0..) |v, i| tmp[shape.transpose(i)] = v;
    for (0..shape.columns) |i| try lift(Row, base, tmp[i * r ..][0..r], ids[0..r], ctx, device);
    for (ids, 0..) |*v, i| v.* = tmp[shape.transpose(i)];
    for (0..shape.columns) |i| try lift(Row, base, ids[i * r ..][0..r], tmp[0..r], ctx, device);
    for (0..shape.columns - 1) |i| try lift(Row, base, ids[i * r + r / 2 ..][0..r], tmp[0..r], ctx, device);
}

pub const Device = struct {
    calls: u128 = 0,
    pub fn sort(d: *Device, ids: []usize, ctx: anytype) !void {
        d.calls += 1;
        std.mem.sort(usize, ids, ctx, @TypeOf(ctx).before);
    }
};

/// Stable ascending order for a strict weak ordering. The built-in
/// device uses a local comparison sort restricted to N entries.
pub fn sort(comptime T: type, a: Allocator, xs: []T, base: usize, comptime less: fn (T, T) bool) !Stats {
    const plan = try Plan.init(xs.len, base);
    var device = Device{};
    try plan.run(T, a, xs, less, &device);
    if (device.calls != plan.stats.calls) return error.InvalidPlan;
    return plan.stats;
}

const Item = struct {
    key: usize,
    index: usize,
    fn earlier(x: Item, y: Item) bool {
        return x.key < y.key;
    }
};

test "stable lifted sort follows the declared number of calls across irregular lengths" {
    const t = std.testing;
    const a = t.allocator;
    var gen = std.Random.DefaultPrng.init(0xccc1);
    for ([_]usize{ 16, 17, 31, 32, 63, 64, 97, 128, 249, 511, 512, 654, 1024, 3249, 8193 }) |length| {
        const xs = try a.alloc(Item, length);
        defer a.free(xs);
        for ([_]usize{ 16, 32, 64, 128 }) |base| {
            if (length < base) continue;
            for (xs, 0..) |*v, i| v.* = .{ .index = i, .key = gen.random().intRangeAtMost(usize, 0, 14) };
            const expected = try a.dupe(Item, xs);
            defer a.free(expected);
            std.mem.sort(Item, expected, {}, struct {
                fn less(_: void, x: Item, y: Item) bool {
                    return x.key < y.key or (x.key == y.key and x.index < y.index);
                }
            }.less);
            _ = try sort(Item, a, xs, base, Item.earlier);
            try t.expectEqualSlices(Item, expected, xs);
        }
    }
}

test "all representable heights obey the polynomial estimate and no transposition loses a row" {
    const t = std.testing;
    for (4..@bitSizeOf(usize)) |h| {
        const n = @as(usize, 1) << @intCast(h);
        for (4..h + 1) |b| {
            const base = @as(usize, 1) << @intCast(b);
            const plan = try Plan.init(n, base);
            try plan.verify();
            const shape = try Shape.init(n, base);
            try t.expect(shape.rows % shape.columns == 0 and 2 * shape.columns * shape.columns <= shape.rows);
            if (n <= 4096) for (0..n) |i| try t.expectEqual(i, shape.inverse(shape.transpose(i)));
        }
    }
    try t.expectError(error.InvalidSize, Plan.init(33, 24));
    try t.expectError(error.InvalidSize, Plan.init(15, 16));
}

test "a device that repeats a row fails without mutating the original" {
    const t = std.testing;
    const bad = struct {
        fn sort(_: @This(), ids: []usize, _: anytype) !void {
            ids[0] = ids[1];
        }
    }{};
    var x: [19]usize = @splat(1);
    x[0] = 3;
    const old = x;
    const plan = try Plan.init(x.len, 16);
    try t.expectError(error.InvalidSort, plan.run(usize, t.allocator, &x, struct {
        fn less(a: usize, b: usize) bool {
            return a < b;
        }
    }.less, bad));
    try t.expectEqualSlices(usize, &old, &x);
}
