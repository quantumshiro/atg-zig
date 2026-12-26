//! Finite Hilbert configurations (§§3–5). Squared distances, rather than
//! lengths, allow an exact rational test, even for irrational distances.
//! All points retain their labels, including coincident points.
const std = @import("std");
const Q = @import("algebra.zig").Rational;
const Matrix = @import("matrix.zig").Matrix;
const Table = Matrix(Q);
const Allocator = std.mem.Allocator;

fn check(q: Q) !void {
    if (q.den <= 0 or !(try Q.init(q.num, q.den)).eql(q)) return error.InvalidRational;
}

fn squared(row: []const Q, other: []const Q, weights: ?[]const Q) !Q {
    var s = Q.zero;
    for (row, other, 0..) |x, y, k| {
        const v = try x.sub(y);
        const square = try v.mul(v);
        s = try s.add(if (weights) |w| try w[k].mul(square) else square);
    }
    return s;
}

/// Rows are sites. A column can have any rational coordinate values.
pub fn distances(a: Allocator, points: Table) !Table {
    for (points.data) |x| try check(x);
    var d = try Table.init(a, points.rows, points.rows);
    errdefer d.deinit();
    for (0..points.rows) |i| for (0..i) |j| {
        const v = try squared(points.row(i), points.row(j), null);
        d.set(i, j, v);
        d.set(j, i, v);
    };
    return d;
}

/// Equality of all labeled pairwise distances, even across ambient dimensions.
pub fn congruent(x: Table, y: Table) !bool {
    if (x.rows != y.rows) return false;
    for (x.data) |p| try check(p);
    for (y.data) |p| try check(p);
    for (0..x.rows) |i| for (0..i) |j| {
        if (!(try squared(x.row(i), x.row(j), null)).eql(try squared(y.row(i), y.row(j), null))) return false;
    };
    return true;
}

fn validate(d: Table) !void {
    if (d.rows != d.cols) return error.InvalidShape;
    for (0..d.rows) |i| for (d.row(i), 0..) |x, j| {
        try check(x);
        if (x.num < 0 or (i == j and x.num != 0) or !x.eql(d.get(j, i))) return error.InvalidDistance;
    };
}

/// Gram matrix centered at the labeled point `origin` by polarization.
pub fn gram(a: Allocator, d: Table, origin: usize) !Table {
    try validate(d);
    if (origin >= d.rows) return error.InvalidIndex;
    var g = try Table.init(a, d.rows, d.rows);
    errdefer g.deinit();
    for (0..d.rows) |i| for (0..d.rows) |j| {
        const dot2 = try (try d.get(i, origin).add(d.get(j, origin))).sub(d.get(i, j));
        g.set(i, j, try dot2.div(Q.int(2)));
    };
    return g;
}

/// Column k represents coeff[:, k] * sqrt(weight[k]). No roots are needed
/// during factorization, certificate checking or affine interpolation.
pub const Frame = struct {
    coeff: Table,
    weight: []const Q,

    pub fn deinit(f: *Frame) void {
        f.coeff.allocator.free(f.weight);
        f.coeff.deinit();
        f.* = undefined;
    }
    pub fn dimension(f: Frame) usize {
        return f.weight.len;
    }
    pub fn distanceSquared(f: Frame, i: usize, j: usize) !Q {
        if (i >= f.coeff.rows or j >= f.coeff.rows) return error.InvalidIndex;
        if (f.coeff.cols != f.dimension()) return error.InvalidShape;
        return squared(f.coeff.row(i), f.coeff.row(j), f.weight);
    }
    pub fn verify(f: Frame, d: Table) !void {
        try validate(d);
        if (d.rows != f.coeff.rows or f.coeff.cols != f.dimension()) return error.InvalidShape;
        for (f.weight) |v| {
            try check(v);
            if (v.num <= 0) return error.NonpositiveWeight;
        }
        for (f.coeff.data) |v| try check(v);
        for (0..d.rows) |i| for (0..i) |j| {
            if (!(try f.distanceSquared(i, j)).eql(d.get(i, j))) return error.InconsistentFrame;
        };
    }
    /// Squared distance between affine combinations. Negative barycentric
    /// coordinates are allowed. This also evaluates every segment in §5.
    pub fn affineSquared(f: Frame, u: []const Q, v: []const Q) !Q {
        if (u.len != f.coeff.rows or v.len != f.coeff.rows or f.dimension() != f.coeff.cols) return error.InvalidShape;
        for ([_][]const Q{ u, v }) |row| {
            var sum = Q.zero;
            for (row) |c| {
                try check(c);
                sum = try sum.add(c);
            }
            if (!sum.eql(Q.one)) return error.NotAffine;
        }
        var result = Q.zero;
        for (f.weight, 0..) |w, k| {
            var component = Q.zero;
            for (u, v, 0..) |b, c, i| component = try component.add(try (try b.sub(c)).mul(f.coeff.get(i, k)));
            result = try result.add(try w.mul(try component.mul(component)));
        }
        return result;
    }
    /// Convert only at the boundary to geometry algorithms using f64.
    pub fn coordinates(f: Frame, a: Allocator) !Matrix(f64) {
        if (f.coeff.cols != f.dimension()) return error.InvalidShape;
        var out = try Matrix(f64).init(a, f.coeff.rows, f.dimension());
        errdefer out.deinit();
        for (f.weight, 0..) |w, k| {
            if (w.num <= 0) return error.NonpositiveWeight;
            const scale = @sqrt(w.toFloat());
            for (0..out.rows) |i| out.set(i, k, scale * f.coeff.get(i, k).toFloat());
        }
        return out;
    }
};

/// Exact, deterministic, rank-revealing LDLᵀ construction. Nonnegative
/// diagonal alone does not suffice: a zero residual diagonal forces its
/// entire row and column to vanish. At most n-1 positive pivots are used.
pub fn realize(a: Allocator, d: Table) !Frame {
    if (d.rows == 0) {
        try validate(d);
        return .{ .coeff = try Table.init(a, 0, 0), .weight = &.{} };
    }
    var g = try gram(a, d, 0);
    defer g.deinit();
    var l = try Table.init(a, d.rows, d.rows - 1);
    defer l.deinit();
    var w: std.ArrayList(Q) = .empty;
    defer w.deinit(a);
    for (1..d.rows) |k| {
        const pivot = g.get(k, k);
        if (pivot.num < 0) return error.NotEuclidean;
        if (pivot.num == 0) {
            for (g.row(k)[k..]) |v| if (v.num != 0) return error.NotEuclidean;
            continue;
        }
        const col = w.items.len;
        try w.append(a, pivot);
        for (k..d.rows) |i| l.set(i, col, try g.get(i, k).div(pivot));
        for (k + 1..d.rows) |i| for (i..d.rows) |j| {
            const r = try g.get(i, j).sub(try l.get(i, col).mul(g.get(k, j)));
            g.set(i, j, r);
            g.set(j, i, r);
        };
    }
    var coeff = try Table.init(a, d.rows, w.items.len);
    errdefer coeff.deinit();
    for (0..d.rows) |i| @memcpy(coeff.row(i), l.row(i)[0..coeff.cols]);
    const weights = try w.toOwnedSlice(a);
    errdefer a.free(weights);
    const f = Frame{ .coeff = coeff, .weight = weights };
    try f.verify(d);
    return f;
}

test "a simplex with irrational coordinate scales, signed affine coordinates and duplicate sites" {
    const a = std.testing.allocator;
    var d = try Table.init(a, 4, 4);
    defer d.deinit();
    for (0..4) |i| for (0..4) |j| {
        if (i % 3 != j % 3) d.set(i, j, Q.one);
    };
    var f = try realize(a, d);
    defer f.deinit();
    try std.testing.expectEqual(2, f.dimension());
    try std.testing.expect(f.weight[1].eql(try Q.init(3, 4)));
    const h = try Q.init(1, 2);
    try std.testing.expect((try f.affineSquared(&.{ h, h, Q.zero, Q.zero }, &.{ Q.zero, Q.zero, Q.one, Q.zero })).eql(f.weight[1]));
    try std.testing.expect((try f.affineSquared(&.{ Q.int(-1), Q.int(2), Q.zero, Q.zero }, &.{ Q.one, Q.zero, Q.zero, Q.zero })).eql(Q.int(4)));
    try std.testing.expectError(error.NotAffine, f.affineSquared(&.{ h, h, h, h }, &.{ h, h, h, h }));
    var coords = try f.coordinates(a);
    defer coords.deinit();
    try std.testing.expectApproxEqAbs(@sqrt(@as(f64, 0.75)), coords.get(2, 1), 1e-14);
    f.coeff.set(1, 0, Q.zero);
    try std.testing.expectError(error.InconsistentFrame, f.verify(d));
}
test "labeled embeddings across dimensions, not just equal multisets of distances" {
    const a = std.testing.allocator;
    var x = try Table.fromSlice(a, 3, 1, &.{ Q.int(0), Q.int(5), Q.int(15) });
    defer x.deinit();
    var y = try Table.fromSlice(a, 3, 2, &.{ Q.int(1), Q.int(-1), Q.int(4), Q.int(3), Q.int(10), Q.int(11) });
    defer y.deinit();
    try std.testing.expect(try congruent(x, y));
    var d = try distances(a, y);
    defer d.deinit();
    var f = try realize(a, d);
    defer f.deinit();
    try std.testing.expectEqual(1, f.dimension());
    std.mem.swap(Q, &x.data[0], &x.data[2]);
    try std.testing.expect(!try congruent(x, y));
}
test "reject indefinite Gram with zero diagonal pivot, bad squared distances, rank zero" {
    const a = std.testing.allocator;
    var d = try Table.init(a, 4, 4);
    defer d.deinit();
    var f = try realize(a, d);
    defer f.deinit();
    try std.testing.expectEqual(0, f.dimension());
    d.set(0, 1, Q.one);
    try std.testing.expectError(error.InvalidDistance, realize(a, d));
    d.set(1, 0, Q.one);
    try std.testing.expectError(error.NotEuclidean, realize(a, d));
    for (0..4) |i| for (0..4) |j| {
        d.set(i, j, Q.int(if (i == j) 0 else if ((i + j) % 2 == 1) 1 else 4));
    };
    try std.testing.expectError(error.NotEuclidean, realize(a, d));
}

fn checkAllocations(a: Allocator) !void {
    var x = try Table.identity(a, 5);
    defer x.deinit();
    var d = try distances(a, x);
    defer d.deinit();
    var f = try realize(a, d);
    defer f.deinit();
    var y = try f.coordinates(a);
    defer y.deinit();
    try std.testing.expectEqual(4, y.cols);
}
test "Hilbert reconstruction releases all intermediate storage on allocation failure" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, checkAllocations, .{});
}
test "empty and singleton configurations have dimension zero" {
    for (0..2) |n| {
        const a = std.testing.allocator;
        var d = try Table.init(a, n, n);
        defer d.deinit();
        var f = try realize(a, d);
        defer f.deinit();
        try f.verify(d);
        try std.testing.expectEqual(0, f.dimension());
        try std.testing.expectError(error.InvalidIndex, f.distanceSquared(n, n));
        try std.testing.expectError(error.InvalidIndex, gram(a, d, n));
    }
}
