//! Exact squared distances on the solid box of Lemma 5.6 and a rational
//! test for a strict error in ordinary distances (Proposition 5.7).
//! Axis 0 is the least significant bit in a vertex number.
const std = @import("std");
const Q = @import("algebra.zig").Rational;
const Table = @import("matrix.zig").Matrix(Q);
const Allocator = std.mem.Allocator;

fn valid(x: Q) !void {
    if (x.den <= 0 or !(try Q.init(x.num, x.den)).eql(x)) return error.InvalidRational;
}

fn count(k: usize) !usize {
    if (k >= @bitSizeOf(usize)) return error.Overflow;
    return @as(usize, 1) << @intCast(k);
}

fn parameters(x: []const Q) !void {
    for (x) |p| {
        try valid(p);
        if (p.num < 0 or p.num > p.den) return error.InvalidParameter;
    }
}

fn table(d: Table, n: usize) !void {
    if (d.rows != n or d.cols != n or d.data.len != try std.math.mul(usize, n, n)) return error.InvalidShape;
    for (0..n) |i| for (d.row(i), 0..) |v, j| {
        try valid(v);
        if (v.num < 0 or (i == j and v.num != 0) or !v.eql(d.get(j, i))) return error.InvalidDistance;
    };
}

/// Whether |sqrt(x2) - sqrt(y2)| > radius. All three arguments are rational.
/// Equality at the boundary is accepted as being within the radius.
pub fn outside(x2: Q, y2: Q, radius: Q) !bool {
    for ([_]Q{ x2, y2, radius }) |v| {
        try valid(v);
        if (v.num < 0) return error.InvalidDistance;
    }
    const lt = x2.order(y2) == .lt;
    const high = if (lt) y2 else x2;
    const low = if (lt) x2 else y2;
    const r2 = try radius.mul(radius);
    const delta = try (try high.sub(low)).sub(r2);
    if (delta.num <= 0) return false;
    const threshold = try (try r2.mul(low)).mul(Q.int(4));
    return (try delta.mul(delta)).order(threshold) == .gt;
}

pub const Violation = struct {
    first: usize,
    second: usize,
    observed_squared: Q,
    expected_squared: Q,
};

/// Borrowed squared side lengths. Zero is permitted for a collapsed axis.
pub const Box = struct {
    weights: []const Q,

    fn validate(b: Box) !void {
        for (b.weights) |w| {
            try valid(w);
            if (w.num < 0) return error.InvalidDistance;
        }
    }
    fn atMask(b: Box, mask: usize) !Q {
        var s = Q.zero;
        var bits = mask;
        while (bits != 0) : (bits &= bits - 1) s = try s.add(b.weights[@ctz(bits)]);
        return s;
    }

    /// Hamming distance with the squared lengths as weights.
    pub fn vertices(b: Box, first: usize, second: usize) !Q {
        try b.validate();
        const n = try count(b.weights.len);
        if (first >= n or second >= n) return error.InvalidIndex;
        return b.atMask(first ^ second);
    }

    /// Avoids building the 2^k corners. Cost is linear in the number of axes.
    pub fn distanceSquared(b: Box, x: []const Q, y: []const Q) !Q {
        if (x.len != b.weights.len or y.len != b.weights.len) return error.InvalidShape;
        try b.validate();
        try parameters(x);
        try parameters(y);
        var s = Q.zero;
        for (x, y, b.weights) |u, v, w| {
            const z = try u.sub(v);
            s = try s.add(try w.mul(try z.mul(z)));
        }
        return s;
    }

    /// Check every pair in a supplied corner table. The first mismatch is
    /// a strict witness against the input radius in the max norm.
    pub fn violation(b: Box, d: Table, radius: Q) !?Violation {
        try b.validate();
        try valid(radius);
        if (radius.num < 0) return error.InvalidDistance;
        const n = try count(b.weights.len);
        try table(d, n);
        for (0..n) |i| for (0..i) |j| {
            const wanted = try b.atMask(i ^ j);
            const seen = d.get(i, j);
            if (try outside(wanted, seen, radius)) return .{
                .first = j,
                .second = i,
                .observed_squared = seen,
                .expected_squared = wanted,
            };
        };
        return null;
    }

    /// Infer squared side lengths from the origin and verify every pair.
    /// The caller owns the returned slice.
    pub fn infer(a: Allocator, d: Table) ![]Q {
        if (d.rows == 0 or !std.math.isPowerOfTwo(d.rows)) return error.InvalidShape;
        const k = std.math.log2_int(usize, d.rows);
        try table(d, d.rows);
        const weights = try a.alloc(Q, k);
        errdefer a.free(weights);
        for (weights, 0..) |*w, i| w.* = d.get(0, try count(i));
        if (try (Box{ .weights = weights }).violation(d, Q.zero) != null) return error.NotBox;
        return weights;
    }
};

/// Affine coefficients for all vertices, in bit order. Applied to the rows
/// of a Hilbert frame these give the interpolated point in that same frame.
pub fn coefficients(a: Allocator, x: []const Q) ![]Q {
    try parameters(x);
    const c = try a.alloc(Q, try count(x.len));
    errdefer a.free(c);
    c[0] = Q.one;
    var n: usize = 1;
    for (x) |t| {
        const u = try Q.one.sub(t);
        for (0..n) |i| {
            c[n + i] = try c[i].mul(t);
            c[i] = try c[i].mul(u);
        }
        n *= 2;
    }
    return c;
}

/// Multilinear interpolation in the ambient coordinates. Use Box.infer
/// on the squared distances first when isometry of the input is required.
pub fn fill(a: Allocator, corners: Table, x: []const Q) ![]Q {
    if (corners.rows != try count(x.len) or
        corners.data.len != try std.math.mul(usize, corners.rows, corners.cols)) return error.InvalidShape;
    try parameters(x);
    for (corners.data) |v| try valid(v);
    var work = try corners.clone(a);
    defer work.deinit();
    var rows = work.rows;
    for (x) |t| {
        const u = try Q.one.sub(t);
        rows /= 2;
        for (0..rows) |i| for (0..work.cols) |j| {
            const left = try u.mul(work.get(2 * i, j));
            const right = try t.mul(work.get(2 * i + 1, j));
            work.set(i, j, try left.add(right));
        };
    }
    return a.dupe(Q, work.row(0));
}

test "rotated rational rectangle with irrational sides, affine and chord interpolation agree" {
    const a = std.testing.allocator;
    const h = @import("hilbert.zig");
    var p = try Table.fromSlice(a, 4, 2, &.{
        Q.int(2), Q.int(1), Q.int(3), Q.int(2),
        Q.int(0), Q.int(3), Q.int(1), Q.int(4),
    });
    defer p.deinit();
    var d = try h.distances(a, p);
    defer d.deinit();
    const weights = try Box.infer(a, d);
    defer a.free(weights);
    try std.testing.expectEqualSlices(Q, &.{ Q.int(2), Q.int(8) }, weights);
    const b = Box{ .weights = weights };
    const x = [_]Q{ try Q.init(1, 3), try Q.init(2, 5) };
    const y = [_]Q{ try Q.init(1, 2), Q.one };
    const u = try coefficients(a, &x);
    defer a.free(u);
    const v = try coefficients(a, &y);
    defer a.free(v);
    const px = try fill(a, p, &x);
    defer a.free(px);
    try std.testing.expectEqualSlices(Q, &.{ try Q.init(23, 15), try Q.init(32, 15) }, px);
    var frame = try h.realize(a, d);
    defer frame.deinit();
    const expected = try b.distanceSquared(&x, &y);
    try std.testing.expect(expected.eql(try Q.init(1321, 450)));
    try std.testing.expect(expected.eql(try frame.affineSquared(u, v)));
    try std.testing.expect((try b.vertices(1, 2)).eql(Q.int(10)));
    d.set(1, 2, Q.int(9));
    d.set(2, 1, Q.int(9));
    try std.testing.expectError(error.NotBox, Box.infer(a, d));
    const witness = (try b.violation(d, try Q.init(1, 10))).?;
    try std.testing.expectEqual(1, witness.first);
    try std.testing.expectEqual(2, witness.second);
    try std.testing.expect(try b.violation(d, try Q.init(1, 5)) == null);
}

test "strict gap, collapsed axes and the zero-dimensional box" {
    const a = std.testing.allocator;
    try std.testing.expect(!try outside(Q.int(9), Q.int(4), Q.one));
    try std.testing.expect(try outside(Q.int(4), Q.int(9), try Q.init(999, 1000)));
    try std.testing.expect(!try outside(Q.one, Q.one, Q.int(10)));
    try std.testing.expectError(error.InvalidDistance, outside(Q.int(-1), Q.zero, Q.one));
    const b = Box{ .weights = &.{Q.zero} };
    try std.testing.expect((try b.distanceSquared(&.{Q.one}, &.{Q.zero})).eql(Q.zero));
    try std.testing.expectError(error.InvalidParameter, b.distanceSquared(&.{Q.int(2)}, &.{Q.zero}));
    try std.testing.expectError(error.InvalidIndex, b.vertices(1, 2));
    var d = try Table.init(a, 1, 1);
    defer d.deinit();
    const empty = try Box.infer(a, d);
    defer a.free(empty);
    try std.testing.expectEqual(0, empty.len);
    const c = try coefficients(a, &.{});
    defer a.free(c);
    try std.testing.expectEqualSlices(Q, &.{Q.one}, c);
    const z = try fill(a, d, &.{});
    defer a.free(z);
    try std.testing.expectEqualSlices(Q, &.{Q.zero}, z);
}
