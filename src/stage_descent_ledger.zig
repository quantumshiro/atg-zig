//! Geometric volume propagation in Lemma 14.1. All volumes share
//! one unit. A symbolic run may divide all budgets and loads by the
//! same power of two. No bit strings of length 2^g are allocated here.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const clock = @import("stage_descent_schedule.zig");
const cells = @import("stage_descent_cells.zig");

pub const Load = struct {
    physical: u128 = 0,
    enabled: u128 = 0,

    pub fn slots(capacity: usize, active: usize, size: u128) !Load {
        if (size == 0 or active > capacity) return error.InvalidVolume;
        return .{ .physical = try math.mul(u128, capacity, size), .enabled = try math.mul(u128, active, size) };
    }
    fn add(x: *Load, y: Load) !void {
        if (y.enabled > y.physical) return error.InvalidVolume;
        x.physical = try math.add(u128, x.physical, y.physical);
        x.enabled = try math.add(u128, x.enabled, y.enabled);
    }
    fn check(x: Load, W: u128, C: u32) !void {
        if (x.enabled > x.physical) return error.InvalidVolume;
        if (x.enabled > W / 16) return error.EnabledVolumeExceeded;
        if (x.physical > @as(u256, C) * W) return error.PhysicalVolumeExceeded;
    }
};

pub const Bounds = struct {
    initial_budget: u128,
    structural: u32,
    /// Contributions to the logarithm of the free assignment count.
    initial_bits: u128,
    descriptor_bits: u128,
    incidence_rate: u32,
    retained_rate: u32,
    /// Exponents of the numbers of original blocks and final replicas.
    block_bits: usize,
    replica_bits: usize,

    pub fn pathRate(b: Bounds) !u32 {
        return math.add(u32, try math.add(u32, b.incidence_rate, b.retained_rate), 2);
    }
    fn check(b: Bounds) !void {
        if (b.structural == 0 or b.initial_budget == 0 or b.replica_bits > b.block_bits) return error.InvalidVolume;
        if (b.initial_bits > b.initial_budget or b.descriptor_bits > b.initial_budget) return error.PathCountExceeded;
        _ = try b.pathRate();
    }
};

pub const Production = struct {
    /// r m R, from the common parent allocation.
    volume: u128,
    first: Load,
    delayed: Load,
    incidences: u128 = 0,
    retained_bits: u128 = 0,
    hardware: u128 = 0,
    /// log₂(d_b q^k).
    merge_bits: usize,

    pub fn merger(p: cells.Parameters) !usize {
        const shape = try p.shape();
        return math.log2_int(usize, p.blocks / shape.next_blocks);
    }
};

pub const Entry = struct {
    height: usize,
    budget: u128,
    input: Load = .{},
    before_bits: u256 = 0,
    blocks_left: usize = 0,
};

pub const Ledger = struct {
    allocator: A,
    entries: []Entry,
    exact: Load,
    hardware: u128,
    final_block_bits: usize,
    assignment_bits: u256,

    pub fn deinit(s: *Ledger) void {
        s.allocator.free(s.entries);
        s.* = undefined;
    }
    pub fn verify(s: Ledger, a: A, heights: clock.Parameters, b: Bounds, initial: Load, records: []const Production) !void {
        var t = try track(a, heights, b, initial, records);
        defer t.deinit();
        if (s.entries.len != t.entries.len or !std.meta.eql(s.exact, t.exact) or s.hardware != t.hardware or
            s.final_block_bits != t.final_block_bits or s.assignment_bits != t.assignment_bits)
            return error.InvalidLedger;
        for (s.entries, t.entries) |x, y| if (!std.meta.eql(x, y)) return error.InvalidLedger;
    }
};

/// Every delayed volume is debited at its actual due height. Values
/// below the cutoff, including unmatched delayed levels, go to exact.
pub fn track(a: A, heights: clock.Parameters, b: Bounds, initial: Load, records: []const Production) !Ledger {
    try b.check();
    try initial.check(b.initial_budget, b.structural);
    var times = try clock.Schedule.init(a, heights);
    defer times.deinit();
    if (records.len != times.levels.len) return error.InvalidSchedule;
    const entries = try a.alloc(Entry, records.len);
    errdefer a.free(entries);
    for (entries, times.levels) |*entry, level| entry.* = .{
        .height = level.height,
        .budget = try level.budget(b.initial_budget).value(),
    };
    var exact = Load{};
    if (entries.len == 0) exact = initial else entries[0].input = initial;
    var blocks = b.block_bits;
    var bits = @as(u256, b.initial_bits) + b.descriptor_bits;
    var hardware: u128 = 0;
    for (entries, times.levels, records, 0..) |*entry, level, r, i| {
        const W = entry.budget;
        try entry.input.check(W, b.structural);
        if (r.volume < W or r.volume - W > W) return error.InvalidVolume;
        if (r.first.enabled > 100 * @as(u256, r.volume) or
            r.first.physical > @as(u256, b.structural) * r.volume or r.delayed.physical > W)
            return error.ProductionExceeded;
        if (bits > @as(u256, try b.pathRate()) * W or r.incidences > @as(u256, b.incidence_rate) * W or
            r.retained_bits > @as(u256, b.retained_rate) * W) return error.PathCountExceeded;
        entry.before_bits = bits;
        bits += @as(u256, r.incidences) + r.retained_bits;
        if (r.merge_bits > blocks - b.replica_bits) return error.ReplicasExhausted;
        blocks -= r.merge_bits;
        entry.blocks_left = blocks;
        hardware = try math.add(u128, hardware, r.hardware);
        if (i + 1 < entries.len) try entries[i + 1].input.add(r.first) else try exact.add(r.first);
        if (level.due) |j| {
            if (j < entries.len) try entries[j].input.add(r.delayed) else try exact.add(r.delayed);
        } else try exact.add(r.delayed);
    }
    return .{ .allocator = a, .entries = entries, .exact = exact, .hardware = hardware, .final_block_bits = blocks, .assignment_bits = bits };
}

test "delayed verifiers and first children reach distinct budgets" {
    const t = std.testing;
    const a = t.allocator;
    const heights = clock.Parameters{ .first = 4096, .cutoff = 1024, .w = 1, .b0 = 0, .d = try clock.Power.init(9, 100), .kappa = try clock.Power.init(1, 10) };
    const bounds = Bounds{ .initial_budget = 32, .structural = 2, .initial_bits = 5, .descriptor_bits = 6, .incidence_rate = 1, .retained_rate = 2, .block_bits = 24, .replica_bits = 4 };
    const input = Load{ .physical = 8, .enabled = 2 };
    var records = [_]Production{
        .{ .volume = 32, .first = .{ .physical = 10, .enabled = 4 }, .delayed = .{ .physical = 7, .enabled = 2 }, .merge_bits = 5, .incidences = 9 },
        .{ .volume = 32 * 8192, .first = .{ .physical = 3, .enabled = 1 }, .delayed = .{ .physical = 1, .enabled = 1 }, .merge_bits = 6 },
        .{ .volume = 32 * 8192 * 8192, .first = .{ .physical = 15, .enabled = 7 }, .delayed = .{ .physical = 6 }, .merge_bits = 7 },
    };
    var r = try track(a, heights, bounds, input, &records);
    defer r.deinit();
    try r.verify(a, heights, bounds, input, &records);
    try t.expectEqual(10, r.entries[1].input.physical);
    try t.expectEqual(11, r.entries[2].input.physical);
    try t.expectEqual(4, r.entries[2].input.enabled);
    try t.expectEqual(20, r.entries[2].before_bits);
    try t.expectEqual(21, r.exact.physical);
    try t.expectEqual(6, r.final_block_bits);
    records[2].merge_bits = 11;
    try t.expectError(error.ReplicasExhausted, track(a, heights, bounds, input, &records));
    records[0].delayed.physical = 33;
    try t.expectError(error.ProductionExceeded, track(a, heights, bounds, input, &records));
}
