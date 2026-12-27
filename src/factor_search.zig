//! Enumerate finite Section 10 schedules in order of increasing length.
//! Rank the compiled images by total Section 11 RAM work per entry.
const std = @import("std");
const chain = @import("factor_chain.zig");
const A = std.mem.Allocator;
const t = std.testing;

pub const Options = struct {
    actions: []const chain.Action = &.{ .freeze, .compact, .normalize, .{ .degree = .{} } },
    depth: usize = 2,
    attempts: usize = 20,
    limits: chain.Limits = .{},
};

pub const Cost = struct {
    kept: u128,
    discarded: u128,

    pub fn total(c: Cost) u128 {
        return c.kept + c.discarded;
    }

    pub fn measure(o: chain.Output, limit: u128) !Cost {
        const k = try o.kept.work(limit);
        return .{ .kept = k, .discarded = try o.discarded.work(limit - k) };
    }
};

pub const Result = struct {
    allocator: A,
    /// Indices into Options.actions. The empty schedule is the baseline.
    indices: []const usize,
    output: chain.Output,
    baseline: u128,
    cost: Cost,
    attempted: usize = 0,
    infeasible: usize = 0,
    complete: bool = false,

    pub fn saved(r: Result) u128 {
        return r.baseline - r.cost.total();
    }

    pub fn deinit(r: *Result) void {
        r.output.deinit();
        r.allocator.free(r.indices);
        r.* = undefined;
    }

    fn consider(r: *Result, input: chain.Input, opts: Options, indices: []const usize, words: []chain.Action) !void {
        for (words, indices) |*v, index| v.* = opts.actions[index];
        var out = chain.compile(r.allocator, input, words, opts.limits) catch |err| switch (err) {
            error.PositionLimit,
            error.SettingLimit,
            error.TermLimit,
            error.ArcLimit,
            error.FieldLimit,
            error.SegmentLimit,
            error.MessageLimit,
            error.TrafficLimit,
            error.PinLimit,
            error.OpenLimit,
            error.BitLimit,
            error.ReadLimit,
            error.NodeLimit,
            error.RecipeLimit,
            error.CodeLimit,
            error.DataLimit,
            error.HeaderLimit,
            error.RecordLimit,
            error.CapacityLimit,
            error.StepLimit,
            error.TableLimit,
            error.QueryLimit,
            error.OperationBudgetExceeded,
            error.InvalidLaneCount,
            error.InfeasibleDegree,
            error.PaddingTooShort,
            error.NoDecrease,
            error.MeanTooHigh,
            error.RmsTooHigh,
            error.LoadTooHigh,
            error.EnergyExceeded,
            error.LevelExceeded,
            error.WidthExceeded,
            error.NoTransform,
            => {
                r.infeasible += 1;
                return;
            },
            else => return err,
        };
        var take = false;
        defer if (!take) out.deinit();
        const cost = Cost.measure(out, r.cost.total() - 1) catch |err| switch (err) {
            error.OperationBudgetExceeded => return,
        };
        const winner = try r.allocator.dupe(usize, indices);
        r.output.deinit();
        r.allocator.free(r.indices);
        r.indices = winner;
        r.output = out;
        r.cost = cost;
        take = true;
    }
};

/// Keep the original on ties. Never skip malformed input, allocation
/// failures or certificate mismatches. A cost above u128 on the baseline
/// returns OperationBudgetExceeded.
pub fn find(a: A, input: chain.Input, opts: Options) !Result {
    var result = blk: {
        var original = try chain.compile(a, input, &.{}, opts.limits);
        errdefer original.deinit();
        const cost = try Cost.measure(original, std.math.maxInt(u128));
        break :blk Result{ .allocator = a, .indices = &.{}, .output = original, .baseline = cost.total(), .cost = cost };
    };
    errdefer result.deinit();
    if (opts.actions.len == 0 or opts.depth == 0) {
        result.complete = true;
        return result;
    }
    const size = @min(opts.depth, opts.attempts);
    const digits = try a.alloc(usize, size);
    defer a.free(digits);
    @memset(digits, 0);
    const words = try a.alloc(chain.Action, size);
    defer a.free(words);
    var len: usize = 1;
    while (result.attempted < opts.attempts and result.cost.total() != 0) {
        result.attempted += 1;
        try result.consider(input, opts, digits[0..len], words[0..len]);
        var j = len;
        while (j != 0) {
            j -= 1;
            digits[j] += 1;
            if (digits[j] < opts.actions.len) break;
            digits[j] = 0;
        } else {
            if (len == opts.depth) {
                result.complete = true;
                break;
            }
            len += 1;
        }
    }
    return result;
}

fn example(a: A) !@import("factor_source.zig").Source {
    return @import("factor_source.zig").compile(a, .{
        .bits = 2,
        .pins = &.{0},
        .copies = 1,
        .shifts = &.{ 0, 0 },
        .vertices = &.{
            .{ .ids = &.{ 0, 1 }, .data = &.{ 1, -1, 1, 1 } },
            .{ .ids = &.{1}, .data = &.{ 1, -1 } },
            .{ .ids = &.{}, .data = &.{1} },
            .{ .ids = &.{}, .data = &.{1} },
            .{ .ids = &.{}, .data = &.{1} },
            .{ .ids = &.{}, .data = &.{1} },
        },
    }, .{});
}

test "schedule search accounts for the complete clock on both input bits" {
    const a = t.allocator;
    var s = try example(a);
    defer s.deinit();
    const x = chain.Input{ .view = s.view, .layout = s.layout };
    var r = try find(a, x, .{ .actions = &.{ .normalize, .compact } });
    defer r.deinit();
    try t.expectEqual(88, r.baseline);
    try t.expectEqual(48, r.cost.total());
    try t.expect(r.complete and r.saved() > 0);
    try t.expectEqual(6, r.attempted);
    try t.expectEqualSlices(usize, &.{1}, r.indices);
    try t.expectError(error.OperationBudgetExceeded, Cost.measure(r.output, r.cost.total() - 1));
    for ([_]u1{ 0, 1 }) |bit| {
        var y = try r.output.replay(a, x, &.{bit}, 1 << 24);
        defer y.deinit();
        try t.expectEqual(r.cost.kept, y.kept.work);
        try t.expectEqual(r.cost.discarded, y.discarded.work);
    }
}

test "schedule search keeps an executable baseline when cut short or capped" {
    const a = t.allocator;
    var s = try example(a);
    defer s.deinit();
    const x = chain.Input{ .view = s.view, .layout = s.layout };
    var r = try find(a, x, .{ .attempts = 1, .limits = .{ .generated = 1 } });
    defer r.deinit();
    try t.expect(!r.complete and r.infeasible == 1);
    try t.expectEqual(0, r.saved());
    var v = try r.output.kept.contract(a, &.{0}, r.baseline);
    defer v.deinit();
    try t.expectEqual(v.work, r.baseline);
    var all = try find(a, x, .{});
    defer all.deinit();
    try t.expect(all.complete and all.attempted == 20 and all.saved() >= 40);
    try t.expectError(error.InvalidDegree, find(a, x, .{ .actions = &.{ .compact, .{ .degree = .{ .degree = 3 } } } }));
    var q = try find(a, x, .{ .attempts = 0 });
    defer q.deinit();
    try t.expect(!q.complete and q.attempted == 0);
    var empty = try find(a, x, .{ .actions = &.{} });
    defer empty.deinit();
    try t.expect(empty.complete and empty.indices.len == 0);
}

test "schedule search propagates a forced bit through a signed chain" {
    const a = t.allocator;
    var s = try @import("factor_source.zig").compile(a, .{
        .bits = 3,
        .pins = &.{0},
        .copies = 1,
        .shifts = &.{ 0, 0, 0 },
        .vertices = &.{
            .{ .ids = &.{1}, .data = &.{ 0, 1 } },
            .{ .ids = &.{ 1, 2 }, .data = &.{ 1, 0, 0, 1 } },
            .{ .ids = &.{ 0, 2 }, .data = &.{ 1, -1, -1, 1 } },
        },
    }, .{});
    defer s.deinit();
    const x = chain.Input{ .layout = s.layout, .view = s.view };
    var r = try find(a, x, .{ .actions = &.{.freeze} });
    defer r.deinit();
    try t.expect(r.complete and r.saved() > 0);
    try t.expectEqualSlices(usize, &.{ 0, 0 }, r.indices);
    try t.expectEqual(2, r.output.stats.frozen_bits);
    try t.expectEqual(128, r.baseline);
    try t.expectEqual(18, r.cost.total());
    for ([_]u1{ 0, 1 }) |pin| {
        var y = try r.output.replay(a, x, &.{pin}, 1 << 22);
        defer y.deinit();
        try t.expectEqual(1, y.kept.paths);
        try t.expectEqual(if (pin == 0) @as(i8, -1) else 1, y.kept.value.signum());
    }
    var q = try find(a, x, .{ .actions = &.{.freeze}, .limits = .{ .freeze_work = 0 } });
    defer q.deinit();
    try t.expect(q.complete and q.infeasible == 2 and q.saved() == 0);
}
