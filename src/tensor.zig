//! Finite tensors on labelled sites. All dimensions are positive. An empty
//! list of dimensions is the scalar format. The zero tensor has zero entries.
const std = @import("std");
const alg = @import("algebra.zig");
const layout = @import("layout.zig");
const Matrix = @import("matrix.zig").Matrix;
const math = std.math;
const Allocator = std.mem.Allocator;

pub fn Tensor(comptime K: type) type {
    const R = alg.Ops(K);
    const M = Matrix(K);
    return struct {
        const Self = @This();
        pub const Scalar = K;
        allocator: Allocator,
        dims: []const usize,
        data: []K,

        pub fn init(a: Allocator, dims: []const usize) !Self {
            const len = try layout.size(dims);
            const shape = try a.dupe(usize, dims);
            errdefer a.free(shape);
            const data = try a.alloc(K, len);
            @memset(data, R.zero);
            return .{ .allocator = a, .dims = shape, .data = data };
        }
        pub fn fromSlice(a: Allocator, dims: []const usize, values: []const K) !Self {
            if (try layout.size(dims) != values.len) return error.InvalidShape;
            const out = try init(a, dims);
            @memcpy(out.data, values);
            return out;
        }
        pub fn clone(self: Self, a: Allocator) !Self {
            return fromSlice(a, self.dims, self.data);
        }
        pub fn deinit(self: *Self) void {
            self.allocator.free(self.dims);
            self.allocator.free(self.data);
            self.* = undefined;
        }
        pub fn get(self: Self, coords: []const usize) !K {
            return self.data[try layout.encode(self.dims, coords)];
        }
        pub fn set(self: Self, coords: []const usize, x: K) !void {
            self.data[try layout.encode(self.dims, coords)] = x;
        }
        pub fn sameShape(self: Self, b: Self) bool {
            return std.mem.eql(usize, self.dims, b.dims);
        }
        pub fn eql(self: Self, b: Self) bool {
            if (!self.sameShape(b)) return false;
            for (self.data, b.data) |x, y| if (!R.eql(x, y)) return false;
            return true;
        }
        pub fn supportSize(self: Self) usize {
            var count: usize = 0;
            for (self.data) |x| count += @intFromBool(!R.eql(x, R.zero));
            return count;
        }
        pub fn scale(self: Self, a: Allocator, c: K) !Self {
            var out = try init(a, self.dims);
            errdefer out.deinit();
            for (out.data, self.data) |*y, x| y.* = try R.mul(x, c);
            return out;
        }
        pub fn add(self: Self, a: Allocator, b: Self) !Self {
            return self.combine(a, b, false);
        }
        pub fn sub(self: Self, a: Allocator, b: Self) !Self {
            return self.combine(a, b, true);
        }
        fn combine(self: Self, a: Allocator, b: Self, minus: bool) !Self {
            if (!self.sameShape(b)) return error.InvalidShape;
            var out = try init(a, self.dims);
            errdefer out.deinit();
            for (out.data, self.data, b.data) |*z, x, y|
                z.* = if (minus) try R.sub(x, y) else try R.add(x, y);
            return out;
        }
        pub fn inner(self: Self, b: Self) !K {
            if (!self.sameShape(b)) return error.InvalidShape;
            var acc = R.zero;
            for (self.data, b.data) |x, y| acc = try R.add(acc, try R.mul(R.conj(x), y));
            return acc;
        }
        /// Scaled sum of squares avoids overflow in intermediate squares.
        pub fn norm(self: Self) !f64 {
            var scale_max: f64 = 0;
            var sum: f64 = 0;
            for (self.data) |x| {
                const v = try alg.Ops(f64).check(R.abs(x));
                if (v == 0) continue;
                if (v > scale_max) {
                    const r = scale_max / v;
                    sum = 1 + sum * r * r;
                    scale_max = v;
                } else {
                    const r = v / scale_max;
                    sum += r * r;
                }
            }
            return alg.Ops(f64).check(scale_max * @sqrt(sum));
        }
        pub fn maxAbs(self: Self) !f64 {
            var m: f64 = 0;
            for (self.data) |x| m = @max(m, try alg.Ops(f64).check(R.abs(x)));
            return m;
        }
        /// Bijective reindexing. Unused output groups carry unit legs.
        pub fn group(self: Self, a: Allocator, groups: []const usize, count: usize) !Self {
            const dims = try layout.groupedShape(a, self.dims, groups, count);
            defer a.free(dims);
            const c = try a.alloc(usize, self.dims.len);
            defer a.free(c);
            const d = try a.alloc(usize, count);
            defer a.free(d);
            var out = try init(a, dims);
            errdefer out.deinit();
            for (self.data, 0..) |x, i| {
                try layout.decode(self.dims, i, c);
                @memset(d, 0);
                for (self.dims, c, groups) |radix, j, g| d[g] = d[g] * radix + j;
                try out.set(d, x);
            }
            return out;
        }
        pub fn permute(self: Self, a: Allocator, order: []const usize) !Self {
            try layout.permutation(self.dims.len, order);
            const inv = try a.alloc(usize, order.len);
            defer a.free(inv);
            for (order, 0..) |j, i| inv[j] = i;
            return self.group(a, inv, order.len);
        }
        /// Row and column groups retain site order. Empty and full cuts are
        /// accepted for the Gaussian cut formula (Appendix A).
        pub fn flatten(self: Self, a: Allocator, left: []const usize) !M {
            const is_row = try layout.mask(a, self.dims.len, left);
            defer a.free(is_row);
            var rows: usize = 1;
            for (self.dims, is_row) |d, r| {
                if (r) rows *= d;
            }
            const out = try M.init(a, rows, self.data.len / rows);
            for (self.data, 0..) |x, i| {
                var j = i;
                var ri: usize = 0;
                var ci: usize = 0;
                var rs: usize = 1;
                var cs: usize = 1;
                var k = self.dims.len;
                while (k != 0) {
                    k -= 1;
                    const d = self.dims[k];
                    if (is_row[k]) {
                        ri += rs * (j % d);
                        rs *= d;
                    } else {
                        ci += cs * (j % d);
                        cs *= d;
                    }
                    j /= d;
                }
                out.set(ri, ci, x);
            }
            return out;
        }
        pub fn cutRank(self: Self, a: Allocator, left: []const usize) !usize {
            var matrix = try self.flatten(a, left);
            defer matrix.deinit();
            return matrix.rank(a);
        }

        /// Site-wise tensor product. At site i the local index is (xᵢ,yᵢ),
        /// with yᵢ moving fastest.
        pub fn product(self: Self, a: Allocator, b: Self) !Self {
            if (self.dims.len != b.dims.len) return error.InvalidShape;
            const dims = try a.alloc(usize, self.dims.len);
            defer a.free(dims);
            for (dims, self.dims, b.dims) |*d, x, y| d.* = try math.mul(usize, x, y);
            var out = try init(a, dims);
            errdefer out.deinit();
            for (out.data, 0..) |*v, i| {
                var j = i;
                var ix: usize = 0;
                var iy: usize = 0;
                var sx: usize = 1;
                var sy: usize = 1;
                var k = dims.len;
                while (k != 0) {
                    k -= 1;
                    const r = j % dims[k];
                    ix += sx * (r / b.dims[k]);
                    iy += sy * (r % b.dims[k]);
                    sx *= self.dims[k];
                    sy *= b.dims[k];
                    j /= dims[k];
                }
                v.* = try R.mul(self.data[ix], b.data[iy]);
            }
            return out;
        }
        pub fn power(self: Self, a: Allocator, n: usize) !Self {
            const dims = try a.alloc(usize, self.dims.len);
            defer a.free(dims);
            @memset(dims, 1);
            var out = try init(a, dims);
            errdefer out.deinit();
            if (self.data.len == 1 or n == 0) {
                out.data[0] = try R.pow(self.data[0], n);
                return out;
            }
            out.data[0] = R.one;
            _ = try math.powi(usize, self.data.len, n);
            for (0..n) |_| {
                const next = try out.product(a, self);
                out.deinit();
                out = next;
            }
            return out;
        }
        pub fn directSum(self: Self, a: Allocator, b: Self) !Self {
            if (self.dims.len != b.dims.len or self.dims.len == 0) return error.InvalidShape;
            const dims = try a.alloc(usize, self.dims.len);
            defer a.free(dims);
            const c = try a.alloc(usize, dims.len);
            defer a.free(c);
            for (dims, self.dims, b.dims) |*d, x, y| d.* = try math.add(usize, x, y);
            var out = try init(a, dims);
            errdefer out.deinit();
            for ([_]Self{ self, b }, 0..) |t, block| for (t.data, 0..) |x, i| {
                try layout.decode(t.dims, i, c);
                if (block == 1) {
                    for (c, self.dims) |*j, d| j.* += d;
                }
                try out.set(c, x);
            };
            return out;
        }

        /// Apply a matrix with shape [new_dimension, old_dimension] to one leg.
        pub fn apply(self: Self, a: Allocator, site: usize, map: M) !Self {
            if (site >= self.dims.len) return error.InvalidIndex;
            if (map.cols != self.dims[site]) return error.InvalidShape;
            const dims = try a.dupe(usize, self.dims);
            defer a.free(dims);
            dims[site] = map.rows;
            const stride = try layout.size(dims[site + 1 ..]);
            var out = try init(a, dims);
            errdefer out.deinit();
            for (0..self.data.len / (stride * map.cols)) |block| {
                for (0..map.rows) |i| for (map.row(i), 0..) |c, j| {
                    if (R.eql(c, R.zero)) continue;
                    const from = self.data[(block * map.cols + j) * stride ..][0..stride];
                    const to = out.data[(block * map.rows + i) * stride ..][0..stride];
                    for (from, to) |x, *v| v.* = try R.add(v.*, try R.mul(x, c));
                };
            }
            return out;
        }
        pub fn restrict(self: Self, a: Allocator, maps: []const M) !Self {
            if (maps.len != self.dims.len) return error.InvalidShape;
            var out = try self.clone(a);
            errdefer out.deinit();
            for (maps, 0..) |map, i| {
                const next = try out.apply(a, i, map);
                out.deinit();
                out = next;
            }
            return out;
        }
    };
}
test "grouping, permutation and flattening keep local leg order" {
    const a = std.testing.allocator;
    const T = Tensor(i64);
    var x = try T.fromSlice(a, &.{ 2, 3, 2 }, &.{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11 });
    defer x.deinit();
    var p = try x.permute(a, &.{ 1, 2, 0 });
    defer p.deinit();
    var q = try p.permute(a, &.{ 2, 0, 1 });
    defer q.deinit();
    try std.testing.expect(x.eql(q));
    var grouped = try x.group(a, &.{ 0, 1, 0 }, 3);
    defer grouped.deinit();
    try std.testing.expectEqualSlices(usize, &.{ 4, 3, 1 }, grouped.dims);
    var m = try x.flatten(a, &.{ 2, 0 });
    defer m.deinit();
    try std.testing.expectEqualSlices(i64, grouped.data, m.data);
    try std.testing.expectEqualSlices(i64, &.{ 0, 2, 4, 1, 3, 5, 6, 8, 10, 7, 9, 11 }, m.data);
    try std.testing.expectEqual(1, try x.cutRank(a, &.{}));
    try std.testing.expectError(error.DuplicateIndex, x.flatten(a, &.{ 0, 0 }));
}

test "local linear maps and semiring laws for a cut" {
    const a = std.testing.allocator;
    const T = Tensor(i64);
    const M = Matrix(i64);
    var x = try T.fromSlice(a, &.{ 2, 2 }, &.{ 1, 0, 0, 1 });
    defer x.deinit();
    var u = try M.fromSlice(a, 2, 2, &.{ 1, 2, 3, 4 });
    defer u.deinit();
    var v = try M.fromSlice(a, 3, 2, &.{ 1, 0, 0, 1, 1, -1 });
    defer v.deinit();
    var y = try x.restrict(a, &.{ u, v });
    defer y.deinit();
    try std.testing.expectEqualSlices(i64, &.{ 1, 2, -1, 3, 4, -1 }, y.data);
    var z = try x.product(a, y);
    defer z.deinit();
    var d = try x.directSum(a, y);
    defer d.deinit();
    try std.testing.expectEqual(4, try z.cutRank(a, &.{0}));
    try std.testing.expectEqual(4, try d.cutRank(a, &.{0}));
    try std.testing.expectEqual(@as(i64, 4), try d.get(&.{ 3, 3 }));
    var cube = try x.power(a, 3);
    defer cube.deinit();
    try std.testing.expectEqual(8, try cube.cutRank(a, &.{0}));
    var unit = try x.power(a, 0);
    defer unit.deinit();
    var identity = try x.product(a, unit);
    defer identity.deinit();
    try std.testing.expect(identity.eql(x));
    var s = try y.scale(a, 2);
    defer s.deinit();
    var diff = try s.sub(a, y);
    defer diff.deinit();
    try std.testing.expect(diff.eql(y));
}

test "Hermitian product, complex norm and stable real norm" {
    const a = std.testing.allocator;
    var x = try Tensor(alg.Complex).fromSlice(a, &.{2}, &.{ .init(0, 3), .init(4, 0) });
    defer x.deinit();
    try std.testing.expectEqual(alg.Complex.init(25, 0), try x.inner(x));
    try std.testing.expectEqual(5.0, try x.norm());
    var y = try Tensor(f64).fromSlice(a, &.{2}, &.{ 3e200, 4e200 });
    defer y.deinit();
    try std.testing.expectApproxEqRel(@as(f64, 5e200), try y.norm(), 1e-15);
    try std.testing.expectEqual(4e200, try y.maxAbs());
}
