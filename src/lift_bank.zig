//! Finite realization of Lift.Family.bank. An unordered partition is
//! sufficient because permuting groups does not change their product.
//! Coordinate zero in a group label denotes a pinned exception.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const M = @import("matrix.zig").Matrix(i64);
const Q = @import("algebra.zig").Rational;
const Powers = @import("lift_colors.zig").Powers;
const Plan = @import("lift.zig").Plan;

pub const Limits = struct {
    max_states: usize = 1_000_000,
    max_cells: usize = 1_000_000,
};

pub const Report = struct {
    high_entries: usize = 0,
    low_entries: usize = 0,
    max_row_bits: u128 = 0,
};

fn sizeBits(x: anytype) u128 {
    return if (x < 2) 0 else @bitSizeOf(@TypeOf(x)) - @as(u128, @clz(x - 1));
}

/// Check the finite assumptions that concern the entries. To have
/// restriction witnesses as well, obtain powers from colors.Powers.init.
pub fn check(plan: Plan, powers: Powers, target: []const i64, approximation: []const Q) !Report {
    try plan.verify();
    if (plan.request.copies != powers.groups.len or target.len != powers.dimension or approximation.len != target.len) return error.InvalidShape;
    if (sizeBits(target.len) > plan.request.format_bits) return error.FormatTooLarge;
    try powers.verify(approximation);
    var report = Report{};
    for (target, approximation) |x, y| {
        if (sizeBits(@abs(x)) > plan.request.entry_bits) return error.EntryTooLarge;
        const z = try plan.split(x, y);
        report.high_entries += @intFromBool(z.high != 0);
        report.low_entries += @intFromBool(z.low.num != 0);
    }
    for (powers.groups, 1..) |g, s| {
        for (g.rows.data) |x| {
            const h = sizeBits(@abs(x));
            report.max_row_bits = @max(report.max_row_bits, h);
            if (h / s + @as(u128, @intFromBool(h % s != 0)) > plan.request.entry_bits) return error.EntryTooLarge;
        }
    }
    return report;
}

/// A row view is live only for the duration of the visitor call.
/// Group positions are read in increasing order even for interlaced groups.
pub const Row = struct {
    width: usize,
    dimension: usize,
    labels: []const usize,
    factors: []const []const i64,
    pin: usize,

    pub fn entry(self: Row, index: usize) !i64 {
        if (index >= self.width) return error.InvalidIndex;
        var value: i64 = 1;
        for (0..self.factors.len + 1) |label| {
            var stride = self.width;
            var pos: usize = 0;
            for (self.labels) |chosen| {
                stride /= self.dimension;
                if (label == chosen) pos = pos * self.dimension + index / stride % self.dimension;
            }
            if (label == 0) {
                if (pos != self.pin) return 0;
            } else {
                value = try math.mul(i64, value, self.factors[label - 1][pos]);
            }
        }
        return value;
    }
};

fn emit(a: A, labels: []const usize, powers: Powers, width: usize, states: *usize, visitor: anytype) !void {
    const max = std.mem.max(usize, labels);
    const count = try a.alloc(usize, max + 1);
    defer a.free(count);
    @memset(count, 0);
    for (labels) |i| count[i] += 1;
    const local = try a.alloc([]const i64, max);
    defer a.free(local);
    const pins = try math.powi(usize, powers.dimension, count[0]);
    var rows = pins;
    for (count[1..]) |s| {
        const mat = powers.groups[s - 1].rows;
        if (mat.rows == 0) return;
        rows = try math.mul(usize, rows, mat.rows);
        if (rows > states.*) return error.StateLimit;
    }
    if (rows > states.*) return error.StateLimit;
    states.* -= rows;
    for (0..rows) |i| {
        var word = i / pins;
        for (count[1..], local) |s, *l| {
            const mat = powers.groups[s - 1].rows;
            l.* = mat.row(word % mat.rows);
            word /= mat.rows;
        }
        try visitor.visit(Row{ .dimension = powers.dimension, .width = width, .labels = labels, .factors = local, .pin = i % pins });
    }
}

/// Enumerate all products. The row limit also charges partial partitions.
/// This low-level interface accepts supplied dictionaries without checking
/// their provenance. Use check or build for an end-to-end finite check.
pub fn visit(a: A, plan: Plan, powers: Powers, limits: Limits, visitor: anytype) !void {
    try plan.verify();
    const b = powers.groups.len;
    if (b != plan.request.copies or powers.dimension == 0) return error.InvalidShape;
    if (b > limits.max_states) return error.StateLimit;
    var width: usize = 1;
    for (powers.groups) |g| {
        width = try math.mul(usize, width, powers.dimension);
        if (g.rows.cols != width or g.rows.data.len != try math.mul(usize, g.rows.rows, width)) return error.InvalidShape;
    }
    const max_groups: usize = @intCast(@min(plan.groups, b));
    const labels = try a.alloc(usize, b);
    defer a.free(labels);
    @memset(labels, 0);
    var states = limits.max_states;
    var i: usize = 0;
    while (true) {
        if (states == 0) return error.StateLimit;
        states -= 1;
        const prefix = labels[0..i];
        const top = if (i == 0) 0 else std.mem.max(usize, prefix);
        if (labels[i] == 0 and std.mem.countScalar(usize, prefix, 0) >= plan.request.exceptions) labels[i] = 1;
        if (labels[i] > @min(top + 1, max_groups)) {
            labels[i] = 0;
            if (i == 0) return;
            i -= 1;
            labels[i] += 1;
        } else if (i + 1 == b) {
            try emit(a, labels, powers, width, &states, visitor);
            labels[i] += 1;
        } else {
            i += 1;
        }
    }
}

const Collector = struct {
    a: A,
    max: usize,
    cells: std.ArrayList(i64) = .empty,
    pub fn visit(self: *Collector, row: Row) !void {
        if (row.width > self.max - self.cells.items.len) return error.CellLimit;
        const next = try self.cells.addManyAsSlice(self.a, row.width);
        for (next, 0..) |*v, j| v.* = try row.entry(j);
    }
};

/// The output includes all rows, retaining possible duplicates. Its
/// columns follow word order. The caller owns the result.
pub fn build(a: A, plan: Plan, powers: Powers, target: []const i64, approximation: []const Q, limits: Limits) !M {
    _ = try check(plan, powers, target, approximation);
    const width = try math.powi(usize, powers.dimension, powers.groups.len);
    if (width > limits.max_cells) return error.CellLimit;
    var out = Collector{ .a = a, .max = limits.max_cells };
    defer out.cells.deinit(a);
    try visit(a, plan, powers, limits, &out);
    const rows = @divExact(out.cells.items.len, width);
    return .{ .allocator = a, .data = try out.cells.toOwnedSlice(a), .cols = width, .rows = rows };
}

fn exercise(a: A) !void {
    const Request = @import("lift.zig").Request;
    const Tensor = @import("tensor.zig").Tensor;
    const Maps = @import("restriction.zig").Maps(Q);
    const Matrix = @import("matrix.zig").Matrix;
    const req = Request{ .copies = 3, .format_bits = 1, .entry_bits = 0, .test_bits = 1, .exceptions = 1, .errors = .{ .divisible = .{ .denominator = 8 } } };
    const plan = try req.plan(8);
    const approximation = try Q.init(1 - 255 * 256, 256);
    const u = [_]Q{ approximation, approximation };
    var v = try Tensor(i64).fromSlice(a, &.{ 1, 1 }, &.{1});
    defer v.deinit();
    var f = try Matrix(Q).fromSlice(a, 2, 1, &u);
    defer f.deinit();
    var g = try Matrix(Q).identity(a, 1);
    defer g.deinit();
    var maps = try Maps.init(a, &.{&.{ f, g }});
    defer maps.deinit();
    var powers = try Powers.init(a, v, maps, 3, .{});
    defer powers.deinit();
    const target = [_]i64{ 1, 1 };
    const report = try check(plan, powers, &target, &u);
    try std.testing.expectEqual(2, report.high_entries);
    try std.testing.expectEqual(2, report.low_entries);
    var rows = try build(a, plan, powers, &target, &u, .{});
    defer rows.deinit();
    // Five set partitions with no exceptions, then three choices of
    // a pinned position, two possible values and two partitions each.
    try std.testing.expectEqual(5 + 3 * 2 * 2, rows.rows);
    try std.testing.expectEqual(8, rows.cols);
    const test_vector = [_]i64{ 1, -1, -1, 1, -1, 1, 1, -1 };
    for (0..rows.rows) |i| {
        var z: i64 = 0;
        for (rows.row(i), test_vector) |x, y| z += x * y;
        try std.testing.expectEqual(0, z);
    }
    try std.testing.expectError(error.CellLimit, build(std.testing.allocator, plan, powers, &target, &u, .{ .max_cells = 12 }));
    try std.testing.expectError(error.StateLimit, build(std.testing.allocator, plan, powers, &target, &u, .{ .max_states = 4 }));
    powers.groups[1].rows.set(0, 1, 0);
    try std.testing.expectError(error.WrongValue, check(plan, powers, &target, &u));
}
test "finite group products, arbitrary exception positions and simultaneous errors" {
    try exercise(std.testing.allocator);
}
test "allocation failures in the finite lift" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, exercise, .{});
}
