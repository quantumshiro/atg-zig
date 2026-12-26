//! Finite pseudometrics, geodesic comparisons and Euclidean witnesses.
//! No test on one finite distance matrix decides modular realizability.
const std = @import("std");
const geom = @import("geometry.zig");
const Matrix = @import("matrix.zig").Matrix;
const finite = @import("algebra.zig").Ops(f64).check;
const math = std.math;
const Allocator = std.mem.Allocator;
const Point = geom.Point;
const Plane = geom.Plane;
pub const Metric = @import("energy.zig").Metric;
fn sq(x: f64) f64 {
    return x * x;
}
fn tolerance(tol: f64) !void {
    if (try finite(tol) < 0) return error.InvalidTolerance;
}

pub fn validate(m: Metric, tol: f64) !void {
    try tolerance(tol);
    if (m.n == 0) return error.EmptySet;
    for (0..m.n) |i| {
        if (try m.get(i, i) > tol) return error.InvalidDiagonal;
        for (0..i) |j| {
            if (@abs(try m.get(i, j) - try m.get(j, i)) > tol) return error.Asymmetric;
        }
    }
    for (0..m.n) |i| for (0..m.n) |j| {
        const d = try m.get(i, j);
        for (0..m.n) |k| if (d > try m.get(i, k) + try m.get(k, j) + tol) return error.TriangleInequality;
    };
}
pub const Interval = struct { lower: f64, upper: f64 };
/// Bounds for δ(S) by diameter and MST. For 3 points use Lemma 4.3.
pub fn diversity(a: Allocator, m: Metric, tol: f64) !Interval {
    try validate(m, tol);
    const best = try a.alloc(f64, m.n);
    defer a.free(best);
    @memset(best, math.inf(f64));
    best[0] = 0;
    var diameter: f64 = 0;
    var tree: f64 = 0;
    for (0..m.n) |_| {
        var cost = math.inf(f64);
        var next: usize = 0;
        for (best, 0..) |v, i| if (v >= 0 and v < cost) {
            cost = v;
            next = i;
        };
        tree = try finite(tree + cost);
        best[next] = -1;
        for (best, 0..) |*v, j| {
            const d = try m.get(next, j);
            diameter = @max(diameter, d);
            v.* = @min(v.*, d);
        }
    }
    if (m.n == 3) tree = @min(tree, try m.get(0, 1) / 2 + try m.get(1, 2) / 2 + try m.get(2, 0) / 2);
    return .{ .lower = diameter, .upper = tree };
}
/// Equivalence classes at exact distance zero. No nontransitive ε-merges.
pub fn quotient(a: Allocator, m: Metric) ![]usize {
    try validate(m, 0);
    const ids = try a.alloc(usize, m.n);
    errdefer a.free(ids);
    var next: usize = 0;
    for (ids, 0..) |*v, i| {
        v.* = next;
        for (0..i) |j| {
            if (try m.get(i, j) == 0) {
                v.* = ids[j];
                break;
            }
        }
        if (v.* == next) next += 1;
    }
    return ids;
}
/// Squared CAT(0) comparison bound for z to the t-point on xy.
pub fn comparison(m: Metric, x: usize, y: usize, z: usize, t: f64) !f64 {
    if (!(t >= 0 and t <= 1)) return error.InvalidParameter;
    const d = try m.get(x, y);
    return finite((1 - t) * sq(try m.get(z, x)) + t * sq(try m.get(z, y)) - t * (1 - t) * d * d);
}
pub fn checkSegment(m: Metric, x: usize, y: usize, p: usize, t: f64, tol: f64) !bool {
    try tolerance(tol);
    if (!(t >= 0 and t <= 1)) return error.InvalidParameter;
    const d = try m.get(x, y);
    if (@abs(try m.get(x, p) - t * d) > tol or @abs(try m.get(p, y) - (1 - t) * d) > tol) return false;
    for (0..m.n) |z| if (try m.get(p, z) > @sqrt(@max(0, try comparison(m, x, y, z, t))) + tol) return false;
    return true;
}
/// Maximum difference between the largest and second largest of the
/// three four-point sums. A tree pseudometric gives zero.
pub fn treeDefect(m: Metric) !f64 {
    var worst: f64 = 0;
    for (0..m.n) |i| for (0..i) |j| for (0..j) |k| for (0..k) |l| {
        var sums = [_]f64{ try m.get(i, j) + try m.get(k, l), try m.get(i, k) + try m.get(j, l), try m.get(i, l) + try m.get(j, k) };
        std.mem.sort(f64, &sums, {}, std.sort.asc(f64));
        worst = @max(worst, try finite(sums[2] - sums[1]));
    };
    return worst;
}
/// Unit cube, vertices ordered by the binary coordinates of their index.
pub fn cubeError(m: Metric) !f64 {
    if (m.n < 2 or !math.isPowerOfTwo(m.n)) return error.InvalidShape;
    var worst: f64 = 0;
    for (0..m.n) |i| for (0..m.n) |j| {
        const d = @sqrt(@as(f64, @floatFromInt(@popCount(i ^ j))));
        worst = @max(worst, @abs(d - try m.get(i, j)));
    };
    return worst;
}

/// Recover coordinates in a finite Hilbert space by pivoted Gram
/// factorization from a base point. Check all reconstructed distances.
/// tol is an absolute tolerance in the original metric units.
pub fn euclidean(a: Allocator, m: Metric, tol: f64) !Matrix(f64) {
    try validate(m, tol);
    var x = try Matrix(f64).init(a, m.n, m.n - 1);
    defer x.deinit();
    const diag = try a.alloc(f64, m.n);
    defer a.free(diag);
    const scale = blk: {
        var v: f64 = 0;
        for (m.data) |d| v = @max(v, d);
        break :blk if (v == 0) 1 else v;
    };
    for (diag, 0..) |*v, i| v.* = sq(try m.get(0, i) / scale);
    var rank: usize = 0;
    while (rank < x.cols) : (rank += 1) {
        var pivot: usize = 0;
        for (diag, 0..) |v, i| if (v > diag[pivot]) {
            pivot = i;
        };
        const length = @sqrt(@max(0, diag[pivot]));
        if (length == 0) break;
        if (length <= @max(tol / scale, @sqrt(math.floatEps(f64) * @as(f64, @floatFromInt(m.n))))) {
            const fits = fit: {
                for (0..m.n) |i| for (0..i) |j| {
                    var d: f64 = 0;
                    for (x.row(i)[0..rank], x.row(j)[0..rank]) |u, v| d = math.hypot(d, u - v);
                    if (@abs(d * scale - try m.get(i, j)) > tol) break :fit false;
                };
                break :fit true;
            };
            if (fits) break;
        }
        for (0..m.n) |i| {
            if (i == pivot) {
                x.set(i, rank, length);
                diag[i] = 0;
                continue;
            }
            var gram = 0.5 * (sq(try m.get(0, pivot) / scale) + sq(try m.get(0, i) / scale) - sq(try m.get(pivot, i) / scale));
            for (0..rank) |j| gram -= x.get(i, j) * x.get(pivot, j);
            const c = try finite(gram / length);
            x.set(i, rank, c);
            diag[i] -= c * c;
        }
    }
    var out = try Matrix(f64).init(a, m.n, rank);
    errdefer out.deinit();
    for (0..m.n) |i| {
        for (out.row(i), x.row(i)[0..rank]) |*u, v| u.* = try finite(scale * v);
        for (0..i) |j| {
            var d: f64 = 0;
            for (out.row(i), out.row(j)) |u, v| d = math.hypot(d, u - v);
            if (@abs(d - try m.get(i, j)) > tol) return error.NotEuclidean;
        }
    }
    return out;
}

/// Interpolate one binary coordinate at a time as in Lemma 5.6. Coordinate
/// zero corresponds to the least significant bit in the row number.
pub fn fillCube(a: Allocator, corners: Matrix(f64), parameters: []const f64) ![]f64 {
    if (parameters.len >= @bitSizeOf(usize) or corners.rows != @as(usize, 1) << @intCast(parameters.len)) return error.InvalidShape;
    var work = try corners.clone(a);
    defer work.deinit();
    var rows = corners.rows;
    for (parameters) |t| {
        if (!(t >= 0 and t <= 1)) return error.InvalidParameter;
        rows /= 2;
        for (0..rows) |i| for (0..work.cols) |j| {
            work.set(i, j, try finite((1 - t) * work.get(2 * i, j) + t * work.get(2 * i + 1, j)));
        };
    }
    return a.dupe(f64, work.row(0));
}

fn fitsDiscs(x: Point, centers: []const Point, radii: []const f64, tol: f64) bool {
    for (centers, radii) |c, r| if (!(Plane.dist(x, c) <= r + tol)) return false;
    return true;
}
/// One-point Kirszbraun extension into the plane. Test the centers and
/// all boundary intersections of the finitely many closed target discs.
pub fn extendPlane(comptime dim: usize, a: Allocator, domain: []const [dim]f64, images: []const Point, x: [dim]f64, tol: f64) !Point {
    try tolerance(tol);
    if (domain.len != images.len) return error.InvalidShape;
    const E = geom.Euclidean(dim);
    try E.validate(domain);
    try E.validate(&.{x});
    try Plane.validate(images);
    if (images.len == 0) return Plane.origin;
    const radii = try a.alloc(f64, images.len);
    defer a.free(radii);
    for (domain, radii, 0..) |u, *r, i| {
        r.* = try finite(E.dist(u, x));
        for (domain[0..i], images[0..i]) |v, w| if (Plane.dist(images[i], w) > E.dist(u, v) + tol) return error.NotLipschitz;
    }
    for (images) |c| if (fitsDiscs(c, images, radii, tol)) return c;
    for (images, 0..) |u, i| for (images[0..i], 0..) |v, j| {
        const d = try finite(Plane.dist(u, v));
        const r = radii[i];
        const s = radii[j];
        if (d == 0 or d > r + s + tol or d + tol < @abs(r - s)) continue;
        const magnitude = @max(d, r, s);
        const dr = d / magnitude;
        const rr = r / magnitude;
        const sr = s / magnitude;
        const base = (dr + (rr - sr) * (rr + sr) / dr) / 2;
        const h = @sqrt(@max(0, (rr - base) * (rr + base)));
        const dir = Point{ (v[0] - u[0]) / d, (v[1] - u[1]) / d };
        const foot = Plane.add(u, Plane.scale(dir, magnitude * base));
        const offset = Plane.scale(.{ -dir[1], dir[0] }, magnitude * h);
        for ([_]Point{ Plane.add(foot, offset), Plane.sub(foot, offset) }) |z| if (fitsDiscs(z, images, radii, tol)) return z;
    };
    return error.NoExtensionFound;
}

test "metric quotient, geodesic comparison and diagonal bounds" {
    const a = std.testing.allocator;
    const m = Metric{ .n = 4, .data = &.{ 0, 2, 1, 1, 2, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0 } };
    const classes = try quotient(a, m);
    defer a.free(classes);
    try std.testing.expectEqualSlices(usize, &.{ 0, 1, 2, 2 }, classes);
    try std.testing.expect(try checkSegment(m, 0, 1, 2, 0.5, 0));
    try std.testing.expectEqual(0, try treeDefect(m));
    const t = Metric{ .n = 3, .data = &.{ 0, 3, 4, 3, 0, 5, 4, 5, 0 } };
    const interval = try diversity(a, t, 0);
    try std.testing.expectEqual(5, interval.lower);
    try std.testing.expectEqual(6, interval.upper);
}
test "cubical Gram recovery and a non-Euclidean square" {
    const a = std.testing.allocator;
    const d = @sqrt(@as(f64, 2));
    const m = Metric{ .n = 4, .data = &.{ 0, 1, 1, d, 1, 0, d, 1, 1, d, 0, 1, d, 1, 1, 0 } };
    try std.testing.expectEqual(0, try cubeError(m));
    try std.testing.expect(try treeDefect(m) > 0);
    var corners = try euclidean(a, m, 1e-11);
    defer corners.deinit();
    try std.testing.expectEqual(2, corners.cols);
    const center = try fillCube(a, corners, &.{ 0.5, 0.5 });
    defer a.free(center);
    try std.testing.expectApproxEqAbs(d / 2, math.hypot(center[0], center[1]), 1e-11);
    const non = Metric{ .n = 4, .data = &.{ 0, 1, 1, 2, 1, 0, 2, 1, 1, 2, 0, 1, 2, 1, 1, 0 } };
    try std.testing.expectError(error.NotEuclidean, euclidean(a, non, 1e-12));
}
test "one point extension into the plane uses a boundary intersection" {
    const a = std.testing.allocator;
    const x = try extendPlane(1, a, &.{ .{0}, .{2} }, &.{ .{ 0, 0 }, .{ 0, 2 } }, .{1}, 1e-12);
    try std.testing.expectEqual(Point{ 0, 1 }, x);
    try std.testing.expectError(error.NotLipschitz, extendPlane(1, a, &.{ .{0}, .{1} }, &.{ .{ 0, 0 }, .{ 0, 2 } }, .{1}, 1e-12));
}
