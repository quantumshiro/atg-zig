//! Full tensor powers and restrictions for a single witness of Definition
//! 5.1. Network index order is site-major, then copy within each site.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const D = @import("algebra.zig").Dyadic;
const M = @import("matrix.zig").Matrix(D);
const T = @import("tensor.zig").Tensor(D);
const wide = @import("wide.zig");
const net = @import("network.zig");
const layout = @import("layout.zig");
const Witness = @import("modular.zig").Witness;

pub const Certificate = struct {
    level: i64,
    max_height: u32,
    operations: u128,
    high: wide.Tensor,
    low: wide.Tensor,

    pub fn deinit(c: *Certificate) void {
        c.high.deinit();
        c.low.deinit();
        c.* = undefined;
    }
};

fn shape(a: A, t: T, n: u32) ![]usize {
    const dims = try a.alloc(usize, t.dims.len);
    errdefer a.free(dims);
    for (t.dims, dims) |d, *v| v.* = try math.powi(usize, d, n);
    _ = try layout.size(dims);
    return dims;
}

/// An unrestricted power uses all coordinate variables as output. A
/// restricted power sums them immediately against the local map factors.
fn power(a: A, t: T, n: u32, maps: ?[]const M, left: *u128) !wide.Tensor {
    const sites = t.dims.len;
    const count = try math.mul(usize, sites, n);
    const extra = if (maps != null) sites else 0;
    // Every base factor is multiplied at least once in the operation plan.
    if (left.* < n) return error.OperationBudgetExceeded;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const aux = arena.allocator();
    const vars = try aux.alloc(usize, try math.add(usize, count, extra));
    const outputs = try aux.alloc(usize, if (maps != null) sites else count);
    const factors = try aux.alloc(net.Factor(D), try math.add(usize, n, extra));
    for (0..n) |b| {
        const ids = try aux.alloc(usize, sites);
        for (t.dims, ids, 0..) |d, *index, s| {
            index.* = s * n + b;
            vars[index.*] = d;
        }
        factors[b] = .{ .variables = ids, .data = t.data };
    }
    if (maps) |local| {
        for (local, 0..) |m, s| {
            const ids = try aux.alloc(usize, try math.add(usize, n, 1));
            ids[0] = count + s;
            outputs[s] = ids[0];
            vars[count + s] = m.rows;
            for (ids[1..], 0..) |*index, b| index.* = s * n + b;
            factors[n + s] = .{ .variables = ids, .data = m.data };
        }
    } else {
        for (outputs, 0..) |*index, i| index.* = i;
    }
    const network = net.Network(D){ .dims = vars, .outputs = outputs, .factors = factors };
    return network.contractWideBudget(a, left);
}

pub fn check(a: A, w: Witness, x: T, y: T, max_ops: u128) !Certificate {
    if (x.dims.len < 2 or x.dims.len != y.dims.len) return error.InvalidShape;
    if (w.n == 0 or w.rate == 0) return error.InvalidPrecision;
    if (w.copy_bits < @bitSizeOf(usize) and w.maps.len > @as(usize, 1) << @intCast(w.copy_bits))
        return error.CopyBudgetExceeded;
    const level = math.cast(i64, @as(u64, w.n) * w.rate) orelse return error.Overflow;
    const dst = try shape(a, x, w.n);
    defer a.free(dst);
    const src = try shape(a, y, w.n);
    defer a.free(src);
    var height: u32 = 0;
    for (w.maps) |term| {
        if (term.len != dst.len) return error.InvalidShape;
        for (term, dst, src) |m, r, c| {
            if (m.rows != r or m.cols != c) return error.InvalidShape;
            for (m.data) |v| {
                // Validate normalization before comparing the height bound.
                if (!(try D.init(v.m, v.exp)).eql(v)) return error.InvalidDyadic;
                height = @max(height, v.height());
            }
        }
    }
    if (height > w.height) return error.HeightExceeded;
    const additions = try math.mul(u128, w.maps.len, try layout.size(dst));
    if (additions > max_ops) return error.OperationBudgetExceeded;
    var remaining = max_ops - additions;
    var high = try power(a, x, w.n, null, &remaining);
    errdefer high.deinit();
    const regrouped = try a.dupe(usize, dst);
    a.free(high.dims);
    high.dims = regrouped;
    for (w.maps) |term| {
        var image = try power(a, y, w.n, term, &remaining);
        defer image.deinit();
        for (high.data, image.data) |*diff, z| try diff.append(a, z, true);
    }
    var low = try wide.Tensor.init(a, dst);
    errdefer low.deinit();
    for (high.data, low.data) |*h, *l| {
        l.* = try h.residue(a, level);
        if (!try l.small(a, level)) return error.Inaccurate;
        try h.append(a, l.*, true);
        if (!h.divisible(level)) return error.InconsistentSplit;
    }
    return .{ .level = level, .max_height = height, .operations = max_ops - remaining, .high = high, .low = low };
}

fn simultaneous(a: A) !void {
    const t = std.testing;
    var x = try T.fromSlice(a, &.{ 1, 1 }, &.{D.one});
    defer x.deinit();
    var m = try M.identity(a, 1);
    defer m.deinit();
    var large = try M.fromSlice(a, 1, 1, &.{.pow2(1000)});
    defer large.deinit();
    var small = try M.fromSlice(a, 1, 1, &.{.pow2(-1000)});
    defer small.deinit();
    const w = Witness{ .maps = &.{ &.{ m, m }, &.{ large, m }, &.{ small, m } }, .n = 1, .rate = 1000, .copy_bits = 2, .height = 1000 };
    var c = try w.checkWide(a, x, x, 100);
    defer c.deinit();
    try t.expectEqual(1000, c.high.data[0].valuation().?);
    try t.expectEqual(-1000, c.low.data[0].valuation().?);
    try t.expectEqual(-1, c.high.data[0].signum());
    try t.expectEqual(-1, c.low.data[0].signum());
}
test "separate high and low certificates with a shared output, including allocation failures" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, simultaneous, .{});
}
test "site-major order and coefficients beyond signed 128 bits" {
    const a = std.testing.allocator;
    const t = std.testing;
    const value = try D.init((@as(i128, 1) << 81) + 1, 0);
    var x = try T.fromSlice(a, &.{ 2, 2 }, &.{ value, .one, .zero, try D.init(-3, 0) });
    defer x.deinit();
    var id = try M.identity(a, 4);
    defer id.deinit();
    const w = Witness{ .maps = &.{&.{ id, id }}, .n = 2, .rate = 4, .height = 0, .copy_bits = 0 };
    try t.expectError(error.Overflow, w.check(a, x, x));
    var result = try w.checkWide(a, x, x, 10000);
    defer result.deinit();
    try t.expectEqualSlices(usize, &.{ 4, 4 }, result.low.dims);
    for (result.high.data, result.low.data) |h, l| {
        try t.expectEqual(0, h.signum());
        try t.expectEqual(0, l.signum());
    }
    try t.expectError(error.OperationBudgetExceeded, w.checkWide(a, x, x, result.operations - 1));
    id.set(1, 2, D.one);
    try t.expectError(error.Inaccurate, w.checkWide(a, x, x, result.operations));
}
