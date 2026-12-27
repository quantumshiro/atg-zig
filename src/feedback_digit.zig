//! Compile a retained dyadic setting of a finite §15 main graph.
//! The checked program is fixed across *all* source words. Only source
//! positions read by a matching pair are included in the truth table.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const plan = @import("feedback_plan.zig");
const report = @import("feedback_report.zig");
const factor = @import("feedback_factor.zig");
const wide = @import("wide.zig");
const side = @import("feedback_side.zig");

/// For an integer graph entry v, the bit of its shifted dyadic residue at
/// setting shift is bit (shift - old) of v in two's complement. The large
/// common denominator cancels. Negative positions are zero.
pub fn coefficient(v: wide.Sum, old: i64, shift: i64) !u1 {
    try v.validate();
    if (v.valuation()) |e| if (e < 0) return error.NonIntegral;
    const position = @as(i128, shift) - old;
    if (position < 0) return 0;
    // The sum of the strictly lower signed digits has magnitude < 2^k.
    // Its contribution to floor(v/2^k) is -1 iff its top sign is negative.
    var borrow: u1 = 0;
    for (v.digits.items) |d| {
        if (d.exp > position) break;
        if (d.exp == position) return ~borrow;
        borrow = @intFromBool(d.sign < 0);
    }
    return borrow;
}

pub const Limits = struct {
    model: plan.Limits = .{},
    report: report.Limits = .{},
    /// Upper bound for the number of entries of the contracted graph.
    graph_entries: usize = 1 << 18,
    /// Maximum number of live pair × source × rail entries.
    truth_entries: usize = 1 << 18,
};

/// The stage's old exponent and the retained output exponent, not its
/// raw bit number at the (potentially enormous) common denominator.
pub const Setting = struct {
    old: i64,
    shift: i64,
};

const Kernel = union(enum) {
    single: report.Digit,
    tree: report.Circuit,
    fn deinit(k: *Kernel) void {
        switch (k.*) {
            inline else => |*value| value.deinit(),
        }
    }
};

pub const Worker = struct {
    allocator: A,
    index: report.Index,
    source_len: usize,
    source_positions: []const usize,
    rail_bits: usize,
    entries: usize,
    kernel: Kernel,

    pub fn deinit(self: *Worker) void {
        self.kernel.deinit();
        self.index.deinit();
        self.allocator.free(self.source_positions);
        self.* = undefined;
    }

    pub fn work(self: Worker) factor.Work {
        return switch (self.kernel) {
            inline else => |k| k.work,
        };
    }

    /// Build from the uncompressed main graph and its public catalog.
    /// Only the length of model.source is used, never its contents.
    /// Existing model.settings are checked but not used for synthesis.
    pub fn compile(a: A, model: plan.Model, setting: Setting, limits: Limits) !Worker {
        const cat = model.catalog;
        const pair_count = try math.mul(usize, cat.selectors.len, cat.descriptors.len);
        if (pair_count > limits.report.pairs) return error.PairLimit;
        try model.check(a, limits.model);
        const e: i64 = @intCast(model.rails);
        if (setting.shift < -30 * e or setting.shift >= 20 * e) return error.OutsideWindow;
        const bound: u128 = if (limits.model.height >= 16) @as(u128, 1) << 64 else @as(u128, 1) << @intCast(4 * limits.model.height);
        if (@abs(setting.old) > bound) return error.InvalidExponent;
        const graph_len = @as(usize, 1) << @intCast(model.graph.pins.len);
        if (graph_len > limits.graph_entries) return error.GraphLimit;
        const selectors = try a.alloc(i64, cat.selectors.len);
        defer a.free(selectors);
        const descriptors = try a.alloc(i64, cat.descriptors.len);
        defer a.free(descriptors);
        for (cat.selectors, selectors) |s, *v| v.* = s.exponent;
        for (cat.descriptors, descriptors) |d, *v| v.* = d.exponent;
        var idx = try report.Index.init(a, selectors, descriptors, setting.old, limits.report);
        errdefer idx.deinit();
        var positions: std.ArrayList(usize) = .empty;
        defer positions.deinit(a);
        const rail_bits = 2 * model.rails;
        for (idx.matches) |p| for (try cat.row(p)) |pin| {
            if (pin != .source or std.mem.indexOfScalar(usize, positions.items, pin.source) != null) continue;
            if (rail_bits + positions.items.len + 1 >= @bitSizeOf(usize)) return error.TruthLimit;
            try positions.append(a, pin.source);
        };
        const sources = @as(usize, 1) << @intCast(positions.items.len);
        const rail_count = try model.coordinates();
        const stride = rail_count * sources;
        if (idx.matches.len > limits.truth_entries / stride) return error.TruthLimit;
        const values = try a.alloc(u1, idx.matches.len * stride);
        defer a.free(values);
        try model.graph.validate(a);
        if (values.len != 0) {
            var graph = try model.graph.contractWide(a, false, limits.model.operations);
            defer graph.deinit();
            const side_count = @as(usize, 1) << @intCast(cat.width);
            for (idx.matches, 0..) |p, rank| {
                const row = try cat.row(p);
                for (0..sources) |src| {
                    var col: usize = 0;
                    for (row) |pin| {
                        const b: u1 = switch (pin) {
                            .literal => |v| v,
                            .source => |pos| blk: {
                                const j = std.mem.indexOfScalar(usize, positions.items, pos).?;
                                break :blk @truncate(src >> @intCast(positions.items.len - 1 - j));
                            },
                        };
                        col = 2 * col + b;
                    }
                    for (0..rail_count) |x| {
                        values[rank * stride + x * sources + src] = try coefficient(graph.data[x * side_count + col], setting.old, setting.shift);
                    }
                }
            }
        }
        const truth = report.Truth{ .rails = rail_bits + positions.items.len, .values = values };
        var kernel: Kernel = if (report.Digit.compile(a, idx, truth, limits.report)) |single|
            .{ .single = single }
        else |err| switch (err) {
            error.UnreadableDigit => .{ .tree = try report.Circuit.compile(a, idx, truth, limits.report) },
            else => return err,
        };
        errdefer kernel.deinit();
        return .{ .allocator = a, .index = idx, .source_len = model.source.len, .source_positions = try positions.toOwnedSlice(a), .rail_bits = rail_bits, .entries = values.len, .kernel = kernel };
    }

    /// Execute one packet. The same checks run for every source and
    /// coordinate. A valid pair from another exponent contributes zero.
    pub fn execute(self: Worker, a: A, pair: side.Pair, source: []const u1, rails: []const u1, limits: factor.Limits) !u1 {
        if (source.len != self.source_len) return error.InvalidSource;
        if (rails.len != self.rail_bits) return error.InvalidRail;
        var packet: [2 * @bitSizeOf(usize) + 1]u1 = undefined;
        const word = packet[0..self.index.width()];
        try self.index.encode(pair, word);
        var local: [@bitSizeOf(usize)]u1 = undefined;
        @memcpy(local[0..rails.len], rails);
        for (self.source_positions, 0..) |pos, i| local[rails.len + i] = source[pos];
        const pins = local[0 .. rails.len + self.source_positions.len];
        return switch (self.kernel) {
            inline else => |k| k.execute(a, pins, word, limits),
        };
    }
};

test "digit coefficient agrees with signed bit extraction and sparse borrowing" {
    const t = std.testing;
    const a = t.allocator;
    var n: i64 = -40;
    while (n <= 40) : (n += 1) {
        var sum = try wide.Sum.fromInt(a, n);
        defer sum.deinit(a);
        const unsigned: u64 = @bitCast(n);
        for (0..64) |i| try t.expectEqual(@as(u1, @truncate(unsigned >> @intCast(i))), try coefficient(sum, -31, @as(i64, @intCast(i)) - 31));
        try t.expectEqual(@as(u1, @intFromBool(n < 0)), try coefficient(sum, math.minInt(i64), math.maxInt(i64)));
        try t.expectEqual(0, try coefficient(sum, 2, 1));
    }
    var big = try wide.Sum.fromAtom(a, .{ .m = 1, .exp = 1_000_000_000_000 });
    defer big.deinit(a);
    try big.add(a, .{ .m = -1, .exp = 0 }, false);
    try t.expectEqual(1, try coefficient(big, 0, 999_999_999_999));
    try t.expectEqual(0, try coefficient(big, 0, 1_000_000_000_000));
    try big.add(a, .{ .m = 1, .exp = -1 }, false);
    try t.expectError(error.NonIntegral, coefficient(big, 0, 0));
}

fn fixture() plan.Model {
    return .{
        .rails = 1,
        .catalog = .{
            .selectors = &.{ .{ .word = .{ .length = 1, .value = 0 }, .exponent = 0 }, .{ .word = .{ .length = 1, .value = 1 }, .exponent = 1 } },
            .descriptors = &.{.{ .word = .{ .length = 0, .value = 0 }, .exponent = 0 }},
            .width = 2,
            .pins = &.{ .{ .source = 3 }, .{ .source = 1 }, .{ .source = 0 }, .{ .literal = 0 } },
        },
        .source = &.{ 0, 1, 0, 0 },
        .graph = .{ .bits = 4, .pins = &.{ 0, 1, 2, 3 }, .gates = &.{ .equal(0, 2), .equal(1, 3) } },
        .settings = &.{},
    };
}

test "digit worker derives a checked four-input test from the graph for all source words" {
    const t = std.testing;
    const a = t.allocator;
    const m = comptime fixture();
    var worker = try Worker.compile(a, m, .{ .old = 0, .shift = 0 }, .{});
    defer worker.deinit();
    try t.expect(worker.kernel == .tree);
    try t.expectEqualSlices(usize, &.{ 3, 1 }, worker.source_positions);
    try t.expectEqual(16, worker.entries);
    for (0..16) |s| for (0..4) |x| {
        const source = [_]u1{ @truncate(s >> 3), @truncate(s >> 2), @truncate(s >> 1), @truncate(s) };
        const rails = [_]u1{ @truncate(x >> 1), @truncate(x) };
        const expected = @intFromBool(rails[0] == source[3] and rails[1] == source[1]);
        try t.expectEqual(expected, try worker.execute(a, .{ .selector = 0, .descriptor = 0 }, &source, &rails, .{}));
    };
    try t.expectEqual(0, try worker.execute(a, .{ .selector = 1, .descriptor = 0 }, m.source, &.{ 0, 1 }, .{}));
    try t.expectError(error.InvalidSource, worker.execute(a, .{ .selector = 0, .descriptor = 0 }, &.{}, &.{ 0, 1 }, .{}));
    try t.expectError(error.WorkerLimit, worker.execute(a, .{ .selector = 0, .descriptor = 0 }, m.source, &.{ 0, 1 }, .{ .steps = worker.work().steps - 1 }));
}

test "digit worker enforces the kept window and independent graph and enumeration caps" {
    const t = std.testing;
    const a = t.allocator;
    const m = comptime fixture();
    try t.expectError(error.OutsideWindow, Worker.compile(a, m, .{ .old = 0, .shift = 20 }, .{}));
    try t.expectError(error.OutsideWindow, Worker.compile(a, m, .{ .old = 0, .shift = -31 }, .{}));
    try t.expectError(error.GraphLimit, Worker.compile(a, m, .{ .old = 0, .shift = 0 }, .{ .graph_entries = 15 }));
    try t.expectError(error.TruthLimit, Worker.compile(a, m, .{ .old = 0, .shift = 0 }, .{ .truth_entries = 15 }));
    var empty = try Worker.compile(a, m, .{ .old = 4, .shift = -30 }, .{});
    defer empty.deinit();
    try t.expectEqual(0, empty.entries);
    try t.expectEqual(0, try empty.execute(a, .{ .selector = 1, .descriptor = 0 }, m.source, &.{ 0, 1 }, .{}));
    var single = try Worker.compile(a, m, .{ .old = 1, .shift = 1 }, .{});
    defer single.deinit();
    try t.expect(single.kernel == .single);
    try t.expectEqual(1, try single.execute(a, .{ .selector = 1, .descriptor = 0 }, m.source, &.{ 0, 0 }, .{}));
}

fn allocateWorker(a: A) !void {
    const m = comptime fixture();
    var w = try Worker.compile(a, m, .{ .old = 0, .shift = 0 }, .{});
    defer w.deinit();
    try std.testing.expectEqual(1, try w.execute(a, .{ .selector = 0, .descriptor = 0 }, m.source, &.{ 0, 1 }, .{}));
}

test "digit worker cleans up after every allocation failure" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, allocateWorker, .{});
}
