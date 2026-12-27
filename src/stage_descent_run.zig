//! Exact telescoping across heights and descents. The initial §10/11
//! approximation is checked separately from the §13 replacements.
//! The exit is an externally evaluated tensor after exact elimination.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const Sum = @import("wide.zig").Sum;
const change = @import("stage_descent_change.zig");
const cost = @import("stage_descent_cost.zig");
const schedule = @import("stage_descent_schedule.zig");

pub const Layer = struct {
    volume: u128,
    descriptors: []const change.Descriptor,
};

pub const Descent = struct {
    p: change.Parameters,
    initial_budget: u128,
    layers: []const Layer,
};

pub const Statistics = struct {
    rails: usize,
    precision: i64,
    denominator: i64 = 0,
    heights: usize = 0,
    discarded: usize = 0,
    paths: usize = 0,
    operations: u128 = 0,
};

/// Source − target = correction + high + low. No scalar denominator is
/// expanded into a dense bit array, even when its exponent is very large.
pub const Difference = struct {
    correction: []Sum,
    high: []Sum,
    low: []Sum,

    fn init(a: A, n: usize) !Difference {
        return .{ .correction = try change.zeros(a, n), .high = try change.zeros(a, n), .low = try change.zeros(a, n) };
    }
    fn add(s: Difference, a: A, t: Difference) !void {
        const n = s.correction.len;
        if (t.correction.len != n or t.high.len != n or t.low.len != n) return error.InvalidShape;
        for (s.correction, t.correction) |*v, x| try v.append(a, x, false);
        for (s.high, t.high) |*v, x| try v.append(a, x, false);
        for (s.low, t.low) |*v, x| try v.append(a, x, false);
    }
    fn start(s: Difference, a: A, x: []const Sum, y: []const Sum, k: i64) !void {
        for (x, y, s.high, s.low) |u, v, *g, *l| {
            try u.validate();
            try v.validate();
            try g.append(a, u, false);
            try g.append(a, v, true);
            l.* = try change.separate(a, g, k);
        }
    }
    pub fn check(s: Difference, a: A, x: []const Sum, y: []const Sum, k: i64, denominator: i64) !void {
        if (k <= 0 or denominator < 0) return error.InvalidPrecision;
        const n = x.len;
        if (n == 0 or y.len != n or s.correction.len != n or s.high.len != n or s.low.len != n) return error.InvalidShape;
        for (x, y, s.correction, s.high, s.low) |u, v, c, g, l| {
            for ([_]Sum{ u, v, c, g, l }) |z| try z.validate();
            if (!c.divisible(-denominator)) return error.HeightExceeded;
            if (!g.divisible(k) or !try l.small(a, k)) return error.Inaccurate;
            var free = try u.clone(a);
            defer free.deinit(a);
            for ([_]Sum{ v, c, g, l }) |z| try free.append(a, z, true);
            if (free.signum() != 0) return error.InvalidChange;
        }
    }
    fn same(d: Difference, a: A, e: Difference) !bool {
        return try change.equal(a, d.correction, e.correction) and try change.equal(a, d.high, e.high) and
            try change.equal(a, d.low, e.low);
    }
};

pub const Run = struct {
    arena: std.heap.ArenaAllocator,
    stats: Statistics,
    steps: []change.Change,
    diff: Difference,

    pub fn deinit(r: *Run) void {
        for (r.steps) |*step| step.deinit();
        r.arena.deinit();
        r.* = undefined;
    }

    pub fn prices(r: Run, a: A, axes: usize) !usize {
        var upper: usize = 0;
        for (r.steps) |s| upper = @max(upper, try s.prices(a, axes));
        return upper;
    }

    pub fn verify(r: Run, a: A, x: []const Sum, y: []const Sum, d: Descent, max_ops: u128) !void {
        var t = try descend(a, x, y, d, max_ops);
        defer t.deinit();
        try r.matches(a, t);
    }

    fn matches(r: Run, a: A, t: Run) !void {
        if (!std.meta.eql(t.stats, r.stats) or r.steps.len != t.steps.len or !try r.diff.same(a, t.diff))
            return error.InvalidRun;
        for (r.steps, t.steps) |s, w| try s.matches(a, w);
    }
};

/// Verify every interface equality between layers. The original and
/// final tables are supplied independently of the intermediate paths.
pub fn descend(a: A, x: []const Sum, y: []const Sum, d: Descent, max_ops: u128) !Run {
    if (x.len == 0 or x.len != y.len) return error.InvalidShape;
    const base = try d.p.window(d.initial_budget, d.initial_budget);
    if (d.layers.len > 248 * @as(u128, d.p.rails)) return error.TooManyHeights;
    if (x.len > max_ops) return error.OperationBudgetExceeded;
    var pool = std.heap.ArenaAllocator.init(a);
    errdefer pool.deinit();
    const mem = pool.allocator();
    const steps = try mem.alloc(change.Change, d.layers.len);
    var made: usize = 0;
    errdefer for (steps[0..made]) |*s| s.deinit();
    var stats = Statistics{ .rails = d.p.rails, .precision = @intCast(@as(u128, 1800) * d.p.rails), .heights = d.layers.len, .operations = x.len };
    const diff = try Difference.init(mem, x.len);
    if (d.layers.len == 0) try diff.start(mem, x, y, base.upper);
    for (steps, d.layers, 0..) |*s, l, i| {
        const W = try (schedule.Factored{ .coefficient = d.initial_budget, .exponent = try math.mul(usize, 13, i) }).value();
        s.* = try change.evaluate(a, x.len, l.descriptors, d.p, W, l.volume, max_ops - stats.operations);
        made += 1;
        if (i == 0) {
            try diff.start(mem, x, s.input, base.upper);
        } else if (!try change.equal(a, steps[i - 1].retained, s.input)) return error.BrokenInterface;
        stats.operations += s.stats.entries;
        stats.paths = try math.add(usize, stats.paths, s.stats.paths);
        stats.discarded = try math.add(usize, stats.discarded, s.stats.discarded);
        stats.denominator = @max(stats.denominator, (try d.p.window(W, l.volume)).denominator);
        try diff.add(mem, .{ .correction = s.correction, .high = s.high, .low = s.low });
    }
    if (steps.len != 0 and !try change.equal(a, steps[steps.len - 1].retained, y)) return error.BrokenInterface;
    try diff.check(a, x, y, stats.precision, stats.denominator);
    return .{ .arena = pool, .stats = stats, .diff = diff, .steps = steps };
}

pub const Transition = struct {
    target: []const Sum,
    descent: Descent,
};

pub const Acceleration = struct {
    arena: std.heap.ArenaAllocator,
    runs: []Run,
    stats: Statistics,
    diff: Difference,
    target: []const Sum,

    pub fn deinit(z: *Acceleration) void {
        for (z.runs) |*r| r.deinit();
        z.arena.deinit();
        z.* = undefined;
    }

    /// A finite sufficient cost proof for the *whole* correction. Return
    /// an error when this particular decomposition misses the saving.
    pub fn certify(z: Acceleration, a: A, axes: usize) !cost.Cover {
        const frame = cost.Frame{ .axes = axes, .rails = z.stats.rails, .denominator = z.stats.denominator };
        var result = try cost.cover(a, frame, z.diff.correction);
        errdefer result.deinit();
        _ = try frame.gap(result.cost.upper);
        return result;
    }
    pub fn verify(z: Acceleration, a: A, source: []const Sum, steps: []const Transition, rails: usize, max_ops: u128) !void {
        var q = try iterate(a, source, steps, rails, max_ops);
        defer q.deinit();
        try z.matches(a, q);
    }

    pub fn matches(z: Acceleration, a: A, q: Acceleration) !void {
        if (!std.meta.eql(z.stats, q.stats) or z.runs.len != q.runs.len or
            !try z.diff.same(a, q.diff) or !try change.equal(a, z.target, q.target)) return error.InvalidRun;
        for (z.runs, q.runs) |r, s| try r.matches(a, s);
    }
};

/// Repeated descents with one common denominator. An empty sequence
/// reproduces a source that already satisfies the desired size bound.
pub fn iterate(a: A, source: []const Sum, steps: []const Transition, rails: usize, max_ops: u128) !Acceleration {
    if (rails == 0 or source.len == 0) return error.InvalidShape;
    if (steps.len > 800 * @as(u128, rails)) return error.TooManyDescents;
    if (source.len > max_ops) return error.OperationBudgetExceeded;
    var pool = std.heap.ArenaAllocator.init(a);
    errdefer pool.deinit();
    const mem = pool.allocator();
    const runs = try mem.alloc(Run, steps.len);
    var made: usize = 0;
    errdefer for (runs[0..made]) |*r| r.deinit();
    var stats = Statistics{ .rails = rails, .precision = math.cast(i64, 1000 * @as(u128, rails)) orelse return error.Overflow, .operations = source.len };
    const diff = try Difference.init(mem, source.len);
    var x = source;
    for (steps, runs) |s, *r| {
        if (s.descent.p.rails != rails) return error.InvalidFrame;
        r.* = try descend(a, x, s.target, s.descent, max_ops - stats.operations);
        made += 1;
        x = s.target;
        stats.operations += r.stats.operations;
        stats.paths = try math.add(usize, stats.paths, r.stats.paths);
        stats.heights = try math.add(usize, stats.heights, r.stats.heights);
        stats.discarded = try math.add(usize, stats.discarded, r.stats.discarded);
        stats.denominator = @max(stats.denominator, r.stats.denominator);
        try diff.add(mem, r.diff);
    }
    try diff.check(a, source, x, stats.precision, stats.denominator);
    const out = try change.zeros(mem, x.len);
    for (out, x) |*v, y| v.* = try y.clone(mem);
    return .{ .arena = pool, .runs = runs, .stats = stats, .diff = diff, .target = out };
}

test "geometric heights, forward interfaces and two complete descents telescope" {
    const t = std.testing;
    const a = t.allocator;
    const p = change.Parameters{ .rails = 1, .path_rate = 2, .precision = 5003, .shift_rate = 1, .descriptor_bits = 2 };
    const first = change.Descriptor{ .exponent = 0, .old = &.{ 1, 0, 0, 1 }, .settings = &.{
        .{ .increment = 0, .discard = true, .output = .{ .small = &.{ 1, 1, 1, 1 } } },
        .{ .increment = 0, .discard = false, .output = .{ .small = &.{ 0, -1, -1, 0 } } },
    } };
    const second = change.Descriptor{ .exponent = 0, .old = &.{ 0, -1, -1, 0 }, .settings = &.{
        .{ .increment = 0, .discard = false, .output = .{ .small = &.{ 0, -1, -1, 0 } } },
    } };
    const d = Descent{ .p = p, .initial_budget = 1, .layers = &.{
        .{ .volume = 1, .descriptors = &.{first} },
        .{ .volume = 8192, .descriptors = &.{second} },
    } };
    var one = try Sum.fromInt(a, @as(i8, 1));
    defer one.deinit(a);
    var minus = try one.shifted(a, 0, true);
    defer minus.deinit(a);
    var mix = try one.clone(a);
    defer mix.deinit(a);
    try mix.add(a, .{ .m = 1, .exp = 1000000 }, false);
    try mix.add(a, .{ .m = -1, .exp = -500000 }, false);
    const x = [_]Sum{ mix, .{}, .{}, one };
    const y = [_]Sum{ .{}, minus, minus, .{} };
    const z = [_]Transition{ .{ .descent = d, .target = &y }, .{ .descent = .{ .p = p, .initial_budget = 1, .layers = &.{} }, .target = &y } };
    var done = try iterate(a, &x, &z, 1, 1000);
    defer done.deinit();
    try done.verify(a, &x, &z, 1, 1000);
    var price = try done.certify(a, 1);
    defer price.deinit();
    try t.expectEqual(1, price.cost.peak);
    try t.expectEqual(2, done.stats.heights);
    try t.expectEqual(1000, done.stats.precision);
    try t.expectEqual(1800, done.runs[0].stats.precision);
    try t.expectEqual(1, done.runs[0].stats.discarded);
    try t.expectEqual(0, try done.runs[0].prices(a, 1));
    try t.expectError(error.BrokenInterface, descend(a, &x, &x, d, 1000));
    try t.expectError(error.OperationBudgetExceeded, iterate(a, &x, &z, 1, 5));
    try done.diff.low[0].add(done.arena.allocator(), .{ .m = 1, .exp = 0 }, false);
    try t.expectError(error.InvalidRun, done.verify(a, &x, &z, 1, 1000));
}
