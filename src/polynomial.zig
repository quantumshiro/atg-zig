//! Sparse Laurent tensors. Exponents are signed. Products group the copies
//! at each site, just as Tensor.product does. Sections 16.1 and 16.4.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const alg = @import("algebra.zig");
const Tensor = @import("tensor.zig").Tensor;
const Matrix = @import("matrix.zig").Matrix;
const layout = @import("layout.zig");

pub fn Family(comptime K: type, comptime n: usize) type {
    const T = Tensor(K);
    const R = alg.Ops(K);
    return struct {
        const Self = @This();
        pub const Exponent = [n]i32;
        pub const Point = [n]K;
        pub const Term = struct { exp: Exponent, value: T };
        pub const ScalarTerm = struct { exp: Exponent, value: K };
        allocator: Allocator,
        dims: []const usize,
        terms: std.ArrayList(Term) = .empty,

        pub fn init(a: Allocator, dims: []const usize) !Self {
            _ = try layout.size(dims);
            return .{ .allocator = a, .dims = try a.dupe(usize, dims) };
        }
        pub fn deinit(self: *Self) void {
            for (self.terms.items) |*t| t.value.deinit();
            self.terms.deinit(self.allocator);
            self.allocator.free(self.dims);
            self.* = undefined;
        }
        pub fn clone(self: Self, a: Allocator) !Self {
            var out = try init(a, self.dims);
            errdefer out.deinit();
            for (self.terms.items) |t| try out.addTerm(t.exp, t.value);
            return out;
        }
        /// Borrowed until the next mutation of the family.
        pub fn coefficient(self: Self, e: Exponent) ?T {
            for (self.terms.items) |t| if (std.mem.eql(i32, &t.exp, &e)) return t.value;
            return null;
        }
        fn insert(self: *Self, e: Exponent, owned: T) !void {
            var v = owned;
            errdefer v.deinit();
            if (!std.mem.eql(usize, self.dims, v.dims)) return error.InvalidShape;
            for (v.data) |x| _ = try R.check(x);
            if (v.supportSize() == 0) {
                v.deinit();
                return;
            }
            for (self.terms.items, 0..) |*t, i| if (std.mem.eql(i32, &e, &t.exp)) {
                const w = try v.add(self.allocator, t.value);
                v.deinit();
                t.value.deinit();
                t.value = w;
                if (w.supportSize() == 0) {
                    var removed = self.terms.swapRemove(i);
                    removed.value.deinit();
                }
                return;
            };
            try self.terms.append(self.allocator, .{ .exp = e, .value = v });
        }
        /// Accumulates a copy and deletes zero coefficients.
        pub fn addTerm(self: *Self, e: Exponent, t: T) !void {
            try self.insert(e, try t.clone(self.allocator));
        }
        pub fn addValues(self: *Self, e: Exponent, values: []const K) !void {
            try self.insert(e, try T.fromSlice(self.allocator, self.dims, values));
        }
        pub fn monomial(e: Exponent, x: Point) !K {
            var t = R.one;
            for (e, x) |k, z| if (k != 0) {
                const f = if (k < 0) try R.div(R.one, z) else z;
                t = try R.mul(t, try R.pow(f, @abs(k)));
            };
            return t;
        }
        pub fn evaluate(self: Self, a: Allocator, x: Point) !T {
            var v = try T.init(a, self.dims);
            errdefer v.deinit();
            for (self.terms.items) |t| {
                const c = try monomial(t.exp, x);
                for (v.data, t.value.data) |*dst, y| dst.* = try R.add(dst.*, try R.mul(c, y));
            }
            return v;
        }
        pub fn product(self: Self, a: Allocator, other: Self) !Self {
            return self.multiply(a, other, null);
        }
        fn multiply(self: Self, a: Allocator, other: Self, limit: ?Exponent) !Self {
            if (self.dims.len != other.dims.len) return error.InvalidShape;
            const dims = try a.alloc(usize, self.dims.len);
            defer a.free(dims);
            for (dims, self.dims, other.dims) |*v, x, y| v.* = try math.mul(usize, x, y);
            var out = try init(a, dims);
            errdefer out.deinit();
            for (self.terms.items) |u| {
                next: for (other.terms.items) |v| {
                    var e: Exponent = undefined;
                    for (&e, u.exp, v.exp, 0..) |*k, x, y, i| {
                        if (limit) |cap| if (@as(i64, x) + y > cap[i]) continue :next;
                        k.* = try math.add(i32, x, y);
                    }
                    try out.insert(e, try u.value.product(a, v.value));
                }
            }
            return out;
        }
        pub fn power(self: Self, a: Allocator, t: usize) !Self {
            return self.powerTruncated(a, t, null);
        }
        /// Rectangular truncation during powering. Discarding high degrees
        /// early is sound only for nonnegative exponents.
        pub fn powerTruncated(self: Self, a: Allocator, t: usize, limit: ?Exponent) !Self {
            if (limit) |cap| {
                for (cap) |k| if (k < 0) return error.InvalidDegree;
                for (self.terms.items) |u| for (u.exp) |k| if (k < 0) return error.NegativeDegree;
            }
            const dims = try a.alloc(usize, self.dims.len);
            defer a.free(dims);
            @memset(dims, 1);
            var out = try init(a, dims);
            errdefer out.deinit();
            try out.addValues(@splat(0), &.{R.one});
            if (t == 0) return out;
            var q = try self.clone(a);
            defer q.deinit();
            var count = t;
            while (count > 0) {
                if (count & 1 != 0) {
                    const v = try out.multiply(a, q, limit);
                    out.deinit();
                    out = v;
                }
                count >>= 1;
                if (count != 0) {
                    const v = try q.multiply(a, q, limit);
                    q.deinit();
                    q = v;
                }
            }
            return out;
        }

        /// Reduce b^degree = sum(rhs) with b=x[variable]. The other
        /// coordinates may be Laurent variables. This also works over K.
        pub fn reduce(self: Self, a: Allocator, variable: usize, degree: i32, rhs: []const ScalarTerm) !Self {
            if (variable >= n) return error.InvalidIndex;
            if (degree <= 0) return error.InvalidDegree;
            for (rhs) |u| if (u.exp[variable] < 0 or u.exp[variable] >= degree) return error.InvalidDegree;
            var pending = try self.clone(a);
            defer pending.deinit();
            var out = try init(a, self.dims);
            errdefer out.deinit();
            while (pending.terms.pop()) |owned| {
                var t = owned;
                defer t.value.deinit();
                if (t.exp[variable] < 0) return error.NegativeDegree;
                if (t.exp[variable] < degree) {
                    try out.addTerm(t.exp, t.value);
                    continue;
                }
                t.exp[variable] -= degree;
                for (rhs) |u| {
                    var e: Exponent = undefined;
                    for (&e, u.exp, t.exp) |*k, x, y| k.* = try math.add(i32, x, y);
                    try pending.insert(e, try t.value.scale(a, u.value));
                }
            }
            return out;
        }

        /// V_ij = x_i ^ e_j. Transposed inverse weights represent any
        /// requested linear functional on the prescribed monomial span.
        pub fn weights(a: Allocator, points: []const Point, exponents: []const Exponent, values: []const K) ![]K {
            const m = points.len;
            if (exponents.len != m or values.len != m) return error.InvalidShape;
            var v = try Matrix(K).init(a, m, m);
            defer v.deinit();
            for (exponents, 0..) |e, i| for (points, 0..) |x, j| {
                v.set(i, j, try monomial(e, x));
            };
            var rhs = try Matrix(K).fromSlice(a, m, 1, values);
            defer rhs.deinit();
            var w = try v.solve(a, rhs);
            defer w.deinit();
            return a.dupe(K, w.data);
        }

        /// Interpolate every entry together, using one elimination. The
        /// caller supplies an unisolvent set of points, including all sheets.
        pub fn interpolate(a: Allocator, points: []const Point, exponents: []const Exponent, samples: []const T) !Self {
            const m = points.len;
            if (m == 0 or samples.len != m or exponents.len != m) return error.InvalidShape;
            var v = try Matrix(K).init(a, m, m);
            defer v.deinit();
            var rhs = try Matrix(K).init(a, m, samples[0].data.len);
            defer rhs.deinit();
            for (points, samples, 0..) |x, t, i| {
                if (!t.sameShape(samples[0])) return error.InvalidShape;
                for (exponents, 0..) |e, j| v.set(i, j, try monomial(e, x));
                @memcpy(rhs.row(i), t.data);
            }
            var w = try v.solve(a, rhs);
            defer w.deinit();
            var out = try init(a, samples[0].dims);
            errdefer out.deinit();
            for (exponents, 0..) |e, i| try out.addValues(e, w.row(i));
            return out;
        }
    };
}

pub const Size = struct {
    total_degree: u64,
    max_l1: u256,
    /// Log2 of the per-entry telescoping estimate in §16.1.
    pub fn roundingLogError(self: Size, bits: u32, parameter_log_bound: f64) !f64 {
        if (parameter_log_bound < 1 or !math.isFinite(parameter_log_bound)) return error.InvalidBound;
        if (self.total_degree == 0 or self.max_l1 == 0) return -math.inf(f64);
        const d: f64 = @floatFromInt(self.total_degree);
        return @log2((@as(f64, @floatFromInt(@as(u128, @truncate(self.max_l1 >> 128)))) * 0x1p128 + @as(f64, @floatFromInt(@as(u128, @truncate(self.max_l1)))))) + 1 - @as(f64, @floatFromInt(bits)) + @log2(d) + d * (parameter_log_bound + 1);
    }
};

/// Degree and coefficient l1 constraints in Definition 16.1. The spectral
/// bound for ALL assignments must be justified by the family construction.
pub fn certificateSize(comptime n: usize, f: Family(i128, n)) !Size {
    var result: Size = .{ .total_degree = 0, .max_l1 = 0 };
    if (f.terms.items.len == 0) return result;
    for (f.terms.items) |t| {
        var d: u64 = 0;
        for (t.exp) |e| {
            if (e < 0) return error.NegativeDegree;
            d = try math.add(u64, d, @intCast(e));
        }
        result.total_degree = @max(result.total_degree, d);
    }
    for (0..f.terms.items[0].value.data.len) |i| {
        var sum: u256 = 0;
        for (f.terms.items) |t| sum += @abs(t.value.data[i]);
        result.max_l1 = @max(result.max_l1, sum);
    }
    return result;
}

test "two-sheet recovery modulo b²=a and Laurent interpolation" {
    const a = std.testing.allocator;
    const Q = alg.Rational;
    const F = Family(Q, 2);
    var p = try F.init(a, &.{2});
    defer p.deinit();
    try p.addValues(.{ 0, 0 }, &.{ Q.one, Q.zero });
    try p.addValues(.{ 0, 1 }, &.{ Q.zero, Q.one });
    var square = try p.power(a, 2);
    defer square.deinit();
    var reduced = try square.reduce(a, 1, 2, &.{.{ .exp = .{ 1, 0 }, .value = Q.one }});
    defer reduced.deinit();
    const points = [_]F.Point{ .{ Q.one, Q.one }, .{ Q.one, Q.int(-1) }, .{ Q.int(4), Q.int(2) }, .{ Q.int(4), Q.int(-2) } };
    var samples: [4]Tensor(Q) = undefined;
    var done: usize = 0;
    defer for (samples[0..done]) |*s| s.deinit();
    for (points, &samples) |x, *s| {
        s.* = try square.evaluate(a, x);
        done += 1;
        var expected = try reduced.evaluate(a, x);
        defer expected.deinit();
        try std.testing.expect(expected.eql(s.*));
    }
    const e = [_]F.Exponent{ .{ 0, 0 }, .{ 1, 0 }, .{ 0, 1 }, .{ 1, 1 } };
    var recovered = try F.interpolate(a, &points, &e, &samples);
    defer recovered.deinit();
    try std.testing.expectEqual(3, recovered.terms.items.len);
    for (reduced.terms.items) |t| try std.testing.expect(t.value.eql(recovered.coefficient(t.exp).?));
    const w = try F.weights(a, &points, &e, &.{ Q.zero, Q.zero, Q.one, Q.zero });
    defer a.free(w);
    try std.testing.expectEqual(try Q.init(2, 3), w[0]);
    try std.testing.expectError(error.Singular, F.weights(a, &(@as([4]F.Point, @splat(points[0]))), &e, &.{ Q.zero, Q.zero, Q.one, Q.zero }));
}
test "integral families combine like terms before measuring certificate size" {
    const a = std.testing.allocator;
    const F = Family(i128, 2);
    var f = try F.init(a, &.{2});
    defer f.deinit();
    try f.addValues(.{ 1, 2 }, &.{ -2, 3 });
    try f.addValues(.{ 1, 2 }, &.{ 2, -3 });
    try std.testing.expectEqual(0, f.terms.items.len);
    try f.addValues(.{ 1, 2 }, &.{ -2, 3 });
    try f.addValues(.{ 0, 0 }, &.{ 1, 4 });
    const size = try certificateSize(2, f);
    try std.testing.expectEqual(3, size.total_degree);
    try std.testing.expectEqual(7, size.max_l1);
    try std.testing.expect(try size.roundingLogError(100, 1) < -80);
    var h = try f.powerTruncated(a, 3, .{ 1, 2 });
    defer h.deinit();
    try std.testing.expectEqual(2, h.terms.items.len);
    try f.addValues(.{ -1, 1 }, &.{ 3, 2 });
    try std.testing.expectError(error.NegativeDegree, f.powerTruncated(a, 3, .{ 1, 2 }));
}
