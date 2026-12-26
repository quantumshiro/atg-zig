//! Hierarchical interpolation on finite subsets, §16.6. Coordinate zero
//! varies fastest, so each base point may have different sheet values.
//! The positive-measure existence theorem lives in S16Interpolation.lean.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const alg = @import("algebra.zig");
const Q = alg.Rational;
const Gaussian = @import("number_field.zig").NumberField(&.{ 1, 0 });
const Tensor = @import("tensor.zig").Tensor;
const Family = @import("polynomial.zig").Family;

/// The log₂ multiplier bound and the minimum sample separation in the
/// positive-measure proof. Inputs describe disks by |center| and radius.
/// Results are numerical estimates. Exact selection uses rational distances.
pub const Bound = struct {
    log_weight: f64,
    log_separation: f64,
    pub const Disk = struct { center_abs: f64, radius: f64 };
    pub fn estimate(disks: []const Disk, d: u32, mass: f64) !Bound {
        if (!(mass > 0 and mass <= 1)) return error.InvalidMeasure;
        const n: f64 = @floatFromInt(disks.len);
        const degree: f64 = @floatFromInt(d);
        var radius: f64 = 0;
        var coefficient: f64 = 1;
        for (disks) |disk| {
            if (!(disk.radius > 0 and disk.center_abs >= 0) or !math.isFinite(disk.radius) or !math.isFinite(disk.center_abs)) return error.InvalidDisk;
            radius += disk.center_abs + disk.radius;
            coefficient += 1 / disk.radius / disk.radius;
        }
        const factor_log = @log2(1 + radius) + @log2(coefficient) + n;
        const result = n * (1 + factor_log) * (degree + 1) * (@log2(degree + 2) - @log2(mass));
        if (!math.isFinite(result)) return error.Overflow;
        return .{ .log_weight = result, .log_separation = @log2(mass) - n - @log2(coefficient) - @log2(degree + 1) };
    }
};

pub fn Grid(comptime K: type, comptime n: usize) type {
    const R = alg.Ops(K);
    const F = Family(K, n);
    const T = Tensor(K);
    return struct {
        const Self = @This();
        pub const Point = F.Point;
        pub const Degrees = [n]u31;
        pub const Exponent = F.Exponent;
        allocator: Allocator,
        degrees: Degrees,
        /// The grid owns both arrays. indices[i] gives the original
        /// candidate number of points[i].
        indices: []const usize,
        points: []const Point,

        pub fn deinit(self: *Self) void {
            self.allocator.free(self.indices);
            self.allocator.free(self.points);
            self.* = undefined;
        }

        pub fn count(degrees: Degrees) !usize {
            var result: usize = 1;
            for (degrees) |d| result = try math.mul(usize, result, @as(usize, d) + 1);
            return result;
        }

        /// Find a grid with distinct sibling coordinates. Duplicate
        /// samples and incomplete fibers are skipped automatically.
        pub fn select(a: Allocator, degrees: Degrees, points: []const Point) !Self {
            return choose(a, degrees, points, null);
        }

        /// As select, with a lower bound on the squared distance of
        /// siblings. Over ℚ and ℚ(i) the check is exact. Backtracking
        /// exhausts possible sibling subsets if necessary.
        pub fn separated(a: Allocator, degrees: Degrees, points: []const Point, min_squared: Q) !Self {
            if (K != Q and K != Gaussian) @compileError("separated needs Rational or Gaussian");
            if (min_squared.num < 0) return error.InvalidSeparation;
            return choose(a, degrees, points, min_squared);
        }

        fn choose(a: Allocator, degrees: Degrees, points: []const Point, min_squared: ?Q) !Self {
            const size = try count(degrees);
            if (size > points.len) return error.NoGrid;
            for (points) |x| {
                for (x) |v| _ = try R.check(v);
            }
            const ids = try a.alloc(usize, size);
            errdefer a.free(ids);
            const selected = try a.alloc(Point, size);
            errdefer a.free(selected);
            if (n == 0) {
                ids[0] = 0;
            } else {
                const all = try a.alloc(usize, points.len);
                defer a.free(all);
                for (all, 0..) |*j, i| j.* = i;
                if (!try fiber(a, points, all, degrees, n, min_squared, ids)) return error.NoGrid;
            }
            for (ids, selected) |j, *p| p.* = points[j];
            return .{ .allocator = a, .degrees = degrees, .indices = ids, .points = selected };
        }

        fn distanceSquared(x: K, y: K) !Q {
            if (K == Q) {
                const d = try x.sub(y);
                return d.mul(d);
            }
            if (K == Gaussian) return (try x.sub(y)).norm();
            unreachable;
        }

        fn siblings(points: []const Point, axis: usize, branches: []const usize, stride: usize, min: ?Q, chosen: []usize) !bool {
            if (min == null or min.?.num == 0) {
                for (chosen, 0..) |*j, i| j.* = i;
                return true;
            }
            var k: usize = 0;
            var next: usize = 0;
            const groups = branches.len / stride;
            while (k < chosen.len) {
                if (groups - next < chosen.len - k) {
                    if (k == 0) return false;
                    k -= 1;
                    next = chosen[k] + 1;
                    continue;
                }
                const x = points[branches[next * stride]][axis];
                for (chosen[0..k]) |j| {
                    const y = points[branches[j * stride]][axis];
                    if ((try distanceSquared(x, y)).order(min.?) == .lt) break;
                } else {
                    chosen[k] = next;
                    k += 1;
                }
                next += 1;
            }
            return true;
        }

        fn fiber(a: Allocator, points: []const Point, ids: []const usize, degrees: Degrees, dim: usize, min: ?Q, out: []usize) !bool {
            if (dim == 0) {
                out[0] = ids[0];
                return true;
            }
            const axis = dim - 1;
            const width = @as(usize, degrees[axis]) + 1;
            const stride = out.len / width;
            const branches = try a.alloc(usize, ids.len);
            defer a.free(branches);
            const group = try a.alloc(usize, ids.len);
            defer a.free(group);
            var used: usize = 0;
            outer: for (ids, 0..) |id, i| {
                const x = points[id][axis];
                for (ids[0..i]) |j| if (R.eql(x, points[j][axis])) continue :outer;
                var size: usize = 0;
                for (ids[i..]) |j| if (R.eql(x, points[j][axis])) {
                    group[size] = j;
                    size += 1;
                };
                if (size < stride) continue;
                if (try fiber(a, points, group[0..size], degrees, axis, min, branches[used..][0..stride])) {
                    used += stride;
                    if (used == out.len and (min == null or min.?.num == 0)) break;
                }
            }
            if (used < out.len) return false;
            const chosen = try a.alloc(usize, width);
            defer a.free(chosen);
            if (!try siblings(points, axis, branches[0..used], stride, min, chosen)) return false;
            for (chosen, 0..) |j, i| @memcpy(out[i * stride ..][0..stride], branches[j * stride ..][0..stride]);
            return true;
        }

        fn factor(self: Self, scratch: []K, axis: usize, start: usize, stride: usize, j: usize, power: usize) !K {
            const coefficients = scratch[0 .. power + 1];
            @memset(coefficients, R.zero);
            coefficients[0] = R.one;
            const x = self.points[start + j * stride][axis];
            var denominator = R.one;
            for (0..@as(usize, self.degrees[axis]) + 1) |i| {
                if (i == j) continue;
                const y = self.points[start + i * stride][axis];
                denominator = try R.mul(denominator, try R.sub(x, y));
                var k = power;
                while (k > 0) : (k -= 1) coefficients[k] = try R.sub(coefficients[k - 1], try R.mul(y, coefficients[k]));
                coefficients[0] = try R.neg(try R.mul(y, coefficients[0]));
            }
            return R.div(coefficients[power], denominator);
        }

        /// Produce the evaluation weights of one coefficient in grid order.
        /// The caller owns the returned slice.
        pub fn weights(self: Self, a: Allocator, exp: Exponent) ![]K {
            var length: usize = 1;
            for (exp, self.degrees) |e, d| {
                if (e < 0 or e > d) return error.InvalidDegree;
                length = @max(length, @as(usize, @intCast(e)) + 1);
            }
            const scratch = try a.alloc(K, length);
            defer a.free(scratch);
            const result = try a.alloc(K, self.points.len);
            errdefer a.free(result);
            @memset(result, R.one);
            var stride: usize = 1;
            if (n != 0) for (self.degrees, exp, 0..) |d, e, axis| {
                const width = @as(usize, d) + 1;
                const step = width * stride;
                var start: usize = 0;
                while (start < self.points.len) : (start += step) {
                    for (0..width) |j| {
                        const w = try self.factor(scratch, axis, start, stride, j, @intCast(e));
                        for (result[start + j * stride ..][0..stride]) |*v| v.* = try R.mul(v.*, w);
                    }
                }
                stride = step;
            };
            return result;
        }

        /// Decode a basis number in mixed radix, coordinate zero first.
        pub fn exponent(self: Self, index: usize) !Exponent {
            if (index >= self.points.len) return error.InvalidIndex;
            var ex: Exponent = undefined;
            var rest = index;
            for (&ex, self.degrees) |*e, d| {
                const width = @as(usize, d) + 1;
                e.* = @intCast(rest % width);
                rest /= width;
            }
            return ex;
        }

        /// Check a caller-supplied linear functional on every basis monomial.
        pub fn verifyRow(self: Self, exp: Exponent, row: []const K) !bool {
            if (row.len != self.points.len) return error.InvalidShape;
            for (exp, self.degrees) |e, d| if (e < 0 or e > d) return error.InvalidDegree;
            for (0..self.points.len) |i| {
                const f = try self.exponent(i);
                var sum = R.zero;
                for (row, self.points) |w, x| sum = try R.add(sum, try R.mul(w, try F.monomial(f, x)));
                if (!R.eql(sum, if (std.mem.eql(i32, &f, &exp)) R.one else R.zero)) return false;
            }
            return true;
        }

        /// Interpolate tensors given in the order of this grid's points.
        pub fn interpolate(self: Self, a: Allocator, samples: []const T) !F {
            if (samples.len != self.points.len) return error.InvalidShape;
            for (samples) |v| if (!std.mem.eql(usize, v.dims, samples[0].dims)) return error.InvalidShape;
            var out = try F.init(a, samples[0].dims);
            errdefer out.deinit();
            var value = try T.init(a, out.dims);
            defer value.deinit();
            for (0..samples.len) |i| {
                const e = try self.exponent(i);
                const row = try self.weights(a, e);
                defer a.free(row);
                @memset(value.data, R.zero);
                for (samples, row) |v, w| {
                    for (value.data, v.data) |*dst, c| dst.* = try R.add(dst.*, try R.mul(w, c));
                }
                try out.addTerm(e, value);
            }
            return out;
        }
    };
}

test "interpolation on nonconstant fibers, skipping incomplete and repeated sheets" {
    const a = std.testing.allocator;
    const G = Grid(Q, 2);
    const points = [_]G.Point{
        .{ Q.int(3), Q.int(9) }, .{ Q.one, Q.one }, .{ Q.one, Q.one }, .{ Q.int(-2), Q.int(4) }, .{ Q.int(-1), Q.one }, .{ Q.int(2), Q.int(4) },
    };
    try std.testing.expectError(error.NoGrid, G.select(a, .{ 1, 1 }, points[0..5]));
    var grid = try G.separated(a, .{ 1, 1 }, &points, Q.int(4));
    defer grid.deinit();
    try std.testing.expectEqualSlices(usize, &.{ 1, 4, 3, 5 }, grid.indices);
    var family = try Family(Q, 2).init(a, &.{2});
    defer family.deinit();
    try family.addValues(.{ 0, 1 }, &.{ Q.int(-3), Q.int(5) });
    try family.addValues(.{ 1, 1 }, &.{ Q.int(-1), Q.int(9) });
    try family.addValues(.{ 1, 0 }, &.{ Q.one, Q.int(-7) });
    var samples: [4]Tensor(Q) = undefined;
    var used: usize = 0;
    defer for (samples[0..used]) |*v| v.deinit();
    for (&samples, grid.points, 0..) |*v, x, i| {
        v.* = try family.evaluate(a, x);
        used += 1;
        const exp = try grid.exponent(i);
        const row = try grid.weights(a, exp);
        defer a.free(row);
        try std.testing.expect(try grid.verifyRow(exp, row));
        row[0] = try row[0].add(Q.one);
        try std.testing.expect(!try grid.verifyRow(exp, row));
    }
    var recovered = try grid.interpolate(a, &samples);
    defer recovered.deinit();
    try std.testing.expectEqual(family.terms.items.len, recovered.terms.items.len);
    for (family.terms.items) |t| try std.testing.expect(t.value.eql(recovered.coefficient(t.exp).?));
    try std.testing.expectError(error.InvalidDegree, grid.weights(a, .{ 2, 1 }));
    try std.testing.expectError(error.InvalidShape, grid.interpolate(a, samples[0..3]));
}

test "separated complex nodes require backtracking" {
    const a = std.testing.allocator;
    const G = Grid(Gaussian, 1);
    const i: Gaussian = .{ .coeff = .{ Q.zero, Q.one } };
    const points = [_]G.Point{ .{Gaussian.zero}, .{i}, .{try i.neg()} };
    var grid = try G.separated(a, .{1}, &points, Q.int(4));
    defer grid.deinit();
    try std.testing.expectEqualSlices(usize, &.{ 1, 2 }, grid.indices);
    try std.testing.expectError(error.NoGrid, G.separated(a, .{1}, &points, Q.int(5)));
    const row = try grid.weights(a, .{1});
    defer a.free(row);
    try std.testing.expect(try grid.verifyRow(.{1}, row));
}

test "empty dimension, constant degree and numerical loss estimate" {
    const a = std.testing.allocator;
    var grid = try Grid(Q, 0).select(a, .{}, &.{.{}});
    defer grid.deinit();
    const row = try grid.weights(a, .{});
    defer a.free(row);
    try std.testing.expect(try grid.verifyRow(.{}, row));
    var constant = try Grid(Q, 1).select(a, .{0}, &.{.{Q.int(9)}});
    defer constant.deinit();
    const unit = try constant.weights(a, .{0});
    defer a.free(unit);
    try std.testing.expectEqualSlices(Q, &.{Q.one}, unit);
    const b = try Bound.estimate(&.{.{ .center_abs = 0, .radius = 1 }}, 2, 0.5);
    try std.testing.expectEqual(36.0, b.log_weight);
    try std.testing.expectApproxEqAbs(-@log2(@as(f64, 24)), b.log_separation, 1e-12);
    try std.testing.expectError(error.InvalidMeasure, Bound.estimate(&.{}, 0, 0));
    try std.testing.expectError(error.InvalidDisk, Bound.estimate(&.{.{ .center_abs = 0, .radius = 0 }}, 2, 1));
}
