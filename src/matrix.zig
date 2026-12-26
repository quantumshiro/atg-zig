//! Row-major dense matrices. All constructors and operations returning matrices
//! allocate new storage. Release each result with deinit().
const std = @import("std");
const alg = @import("algebra.zig");
const Allocator = std.mem.Allocator;
const math = std.math;

pub fn Matrix(comptime K: type) type {
    const R = alg.Ops(K);
    return struct {
        const Self = @This();
        allocator: Allocator,
        rows: usize,
        cols: usize,
        data: []K,

        pub fn init(allocator: Allocator, rows: usize, cols: usize) !Self {
            const data = try allocator.alloc(K, try math.mul(usize, rows, cols));
            @memset(data, R.zero);
            return .{ .allocator = allocator, .rows = rows, .cols = cols, .data = data };
        }
        pub fn fromSlice(a: Allocator, m: usize, n: usize, values: []const K) !Self {
            if (try math.mul(usize, m, n) != values.len) return error.InvalidShape;
            const out = try init(a, m, n);
            @memcpy(out.data, values);
            return out;
        }
        pub fn identity(a: Allocator, n: usize) !Self {
            var out = try init(a, n, n);
            for (0..n) |i| out.set(i, i, R.one);
            return out;
        }
        pub fn clone(self: Self, a: Allocator) !Self {
            return fromSlice(a, self.rows, self.cols, self.data);
        }
        pub fn deinit(self: *Self) void {
            self.allocator.free(self.data);
            self.* = undefined;
        }
        pub fn row(self: Self, i: usize) []K {
            std.debug.assert(i < self.rows);
            return self.data[i * self.cols ..][0..self.cols];
        }
        pub fn get(self: Self, i: usize, j: usize) K {
            return self.row(i)[j];
        }
        pub fn set(self: Self, i: usize, j: usize, x: K) void {
            self.row(i)[j] = x;
        }
        pub fn eql(self: Self, other: Self) bool {
            if (self.rows != other.rows or self.cols != other.cols) return false;
            for (self.data, other.data) |x, y| if (!R.eql(x, y)) return false;
            return true;
        }
        pub fn transpose(self: Self, a: Allocator) !Self {
            const out = try init(a, self.cols, self.rows);
            for (0..self.rows) |i| for (self.row(i), 0..) |x, j| {
                out.set(j, i, x);
            };
            return out;
        }
        pub fn submatrix(self: Self, a: Allocator, rows: []const usize, cols: []const usize) !Self {
            for (rows) |i| if (i >= self.rows) return error.InvalidIndex;
            for (cols) |j| if (j >= self.cols) return error.InvalidIndex;
            const out = try init(a, rows.len, cols.len);
            for (rows, 0..) |i, ii| for (cols, 0..) |j, jj| {
                out.set(ii, jj, self.get(i, j));
            };
            return out;
        }
        pub fn add(self: Self, a: Allocator, b: Self) !Self {
            if (self.rows != b.rows or self.cols != b.cols) return error.InvalidShape;
            var out = try init(a, self.rows, self.cols);
            errdefer out.deinit();
            for (self.data, b.data, out.data) |x, y, *z| z.* = try R.add(x, y);
            return out;
        }
        pub fn mul(self: Self, a: Allocator, b: Self) !Self {
            if (self.cols != b.rows) return error.InvalidShape;
            var out = try init(a, self.rows, b.cols);
            errdefer out.deinit();
            for (0..self.rows) |i| for (self.row(i), 0..) |x, k| {
                if (R.eql(x, R.zero)) continue;
                for (b.row(k), out.row(i)) |y, *z| z.* = try R.add(z.*, try R.mul(x, y));
            };
            return out;
        }
        pub fn kronecker(self: Self, a: Allocator, b: Self) !Self {
            var out = try init(a, try math.mul(usize, self.rows, b.rows), try math.mul(usize, self.cols, b.cols));
            errdefer out.deinit();
            for (0..self.rows) |i| for (self.row(i), 0..) |x, j| {
                for (0..b.rows) |p| for (b.row(p), 0..) |y, q| {
                    out.set(i * b.rows + p, j * b.cols + q, try R.mul(x, y));
                };
            };
            return out;
        }

        fn swapRows(self: Self, i: usize, j: usize) void {
            if (i != j) for (self.row(i), self.row(j)) |*x, *y| std.mem.swap(K, x, y);
        }

        fn tolerance(self: Self, rel: f64) !f64 {
            if (!math.isFinite(rel) or rel < 0 or (!R.approximate and rel != 0)) return error.InvalidTolerance;
            if (!R.approximate) return 0;
            var max: f64 = 0;
            for (self.data) |x| max = @max(max, R.abs(try R.check(x)));
            return alg.Ops(f64).check(max * rel);
        }

        fn findPivot(self: Self, start: usize, col: usize, tol: f64) ?usize {
            var best: ?usize = null;
            var max = tol;
            for (start..self.rows) |i| {
                const x = self.get(i, col);
                if (R.approximate) {
                    const size = R.abs(x);
                    if (size > max) {
                        max = size;
                        best = i;
                    }
                } else if (!R.eql(x, R.zero)) return i;
            }
            return best;
        }

        const Elimination = struct { count: usize, last: K, odd: bool };
        /// Exact rings use fraction-free Bareiss elimination, also for rectangular
        /// matrices. Floating-point elimination uses partial row pivoting.
        fn eliminate(self: Self, rel: f64, need_det: bool, indices: ?*PivotIndices) !Elimination {
            const tol = try self.tolerance(rel);
            var r: usize = 0;
            var last = R.one;
            var odd = false;
            for (0..self.cols) |j| {
                if (r == self.rows) break;
                const p = self.findPivot(r, j, tol) orelse continue;
                if (indices) |id| {
                    std.mem.swap(usize, &id.rows[r], &id.rows[p]);
                    id.cols[r] = j;
                }
                self.swapRows(r, p);
                odd = odd != (p != r);
                const pivot = self.get(r, j);
                for (r + 1..self.rows) |i| {
                    const below = self.get(i, j);
                    const factor = if (R.approximate) try R.div(below, pivot) else below;
                    self.set(i, j, R.zero);
                    for (j + 1..self.cols) |k| {
                        const x = self.get(i, k);
                        const y = self.get(r, k);
                        const z = if (R.approximate)
                            try R.sub(x, try R.mul(factor, y))
                        else if (@typeInfo(K) == .int and @bitSizeOf(K) <= 128) blk: {
                            const wide = @as(i256, pivot) * x - @as(i256, below) * y;
                            break :blk math.cast(K, try alg.Ops(i256).div(wide, last)) orelse return error.Overflow;
                        } else try R.div(try R.sub(try R.mul(pivot, x), try R.mul(below, y)), last);
                        self.set(i, k, z);
                    }
                }
                last = if (R.approximate) (if (need_det) try R.mul(last, pivot) else R.one) else pivot;
                r += 1;
            }
            return .{ .count = r, .last = last, .odd = odd };
        }

        pub fn rank(self: Self, a: Allocator) !usize {
            return self.rankTol(a, 0);
        }
        /// Treat pivots of absolute value ≤ rel * max |aᵢⱼ| as zero.
        pub fn rankTol(self: Self, a: Allocator, rel: f64) !usize {
            var copy = try self.clone(a);
            defer copy.deinit();
            return (try copy.eliminate(rel, false, null)).count;
        }
        pub fn determinant(self: Self, a: Allocator) !K {
            if (self.rows != self.cols) return error.NotSquare;
            var copy = try self.clone(a);
            defer copy.deinit();
            const result = try copy.eliminate(0, true, null);
            if (result.count != self.rows) return R.zero;
            return if (result.odd) try R.neg(result.last) else result.last;
        }

        pub const PivotIndices = struct {
            allocator: Allocator,
            rows: []usize,
            cols: []usize,
            count: usize,
            pub fn deinit(p: *PivotIndices) void {
                p.allocator.free(p.rows);
                p.allocator.free(p.cols);
                p.* = undefined;
            }
            pub fn minor(p: PivotIndices, a: Allocator, m: Self) !Self {
                return m.submatrix(a, p.rows[0..p.count], p.cols[0..p.count]);
            }
        };
        /// The first count row/column indices select a nonsingular minor
        /// in the original matrix over an exact field.
        pub fn pivots(self: Self, a: Allocator) !PivotIndices {
            var copy = try self.clone(a);
            defer copy.deinit();
            const rows = try a.alloc(usize, self.rows);
            errdefer a.free(rows);
            const cols = try a.alloc(usize, @min(self.rows, self.cols));
            errdefer a.free(cols);
            for (rows, 0..) |*v, i| v.* = i;
            @memset(cols, 0);
            var out = PivotIndices{ .allocator = a, .rows = rows, .cols = cols, .count = 0 };
            out.count = (try copy.eliminate(0, false, &out)).count;
            return out;
        }

        /// Over a field, return the unique solution to A X = B. Over a ring,
        /// report NonExactDivision if the chosen elimination requires fractions.
        pub fn solve(self: Self, a: Allocator, b: Self) !Self {
            if (self.rows != self.cols or self.rows != b.rows) return error.InvalidShape;
            var x = try self.clone(a);
            defer x.deinit();
            var y = try b.clone(a);
            errdefer y.deinit();
            _ = try x.tolerance(0);
            for (0..x.rows) |j| {
                const p = x.findPivot(j, j, 0) orelse return error.Singular;
                x.swapRows(p, j);
                y.swapRows(p, j);
                const pivot = x.get(j, j);
                for (x.row(j)[j..]) |*v| v.* = try R.div(v.*, pivot);
                for (y.row(j)) |*v| v.* = try R.div(v.*, pivot);
                for (0..x.rows) |i| {
                    if (i == j) continue;
                    const c = x.get(i, j);
                    for (x.row(i)[j..], x.row(j)[j..]) |*u, v| u.* = try R.sub(u.*, try R.mul(c, v));
                    for (y.row(i), y.row(j)) |*u, v| u.* = try R.sub(u.*, try R.mul(c, v));
                }
            }
            return y;
        }
        pub fn inverse(self: Self, a: Allocator) !Self {
            if (self.rows != self.cols) return error.NotSquare;
            var id = try identity(a, self.rows);
            defer id.deinit();
            return self.solve(a, id);
        }
        pub const Factorization = struct {
            u: Self,
            v: Self,
            pub fn deinit(f: *Factorization) void {
                f.u.deinit();
                f.v.deinit();
                f.* = undefined;
            }
        };
        /// A=UV, with inner dimension equal to the rank. Exact fields:
        /// original pivot columns and their coordinates by row reduction.
        /// Real/complex numbers: twice-orthogonalized columns, as required
        /// for the isometric factor in §17.3. Use positive relative tolerance
        /// for inexact input. A zero matrix factors through dimension zero.
        pub fn rankFactor(self: Self, a: Allocator, rel: f64) !Factorization {
            const tol = try self.tolerance(rel);
            const cap = @min(self.rows, self.cols);
            var temp = try init(a, self.rows, cap);
            defer temp.deinit();
            var work = try self.clone(a);
            defer work.deinit();
            var r: usize = 0;
            if (R.approximate) {
                for (0..self.cols) |j| {
                    if (r == cap) break;
                    for (0..2) |_| for (0..r) |i| {
                        var dot = R.zero;
                        for (0..self.rows) |p| dot = try R.add(dot, try R.mul(R.conj(temp.get(p, i)), work.get(p, j)));
                        for (0..self.rows) |p| work.set(p, j, try R.sub(work.get(p, j), try R.mul(temp.get(p, i), dot)));
                    };
                    var norm: f64 = 0;
                    for (0..self.rows) |p| norm = math.hypot(norm, R.abs(work.get(p, j)));
                    if (norm <= tol) continue;
                    const c: K = if (K == f64) norm else .init(norm, 0);
                    for (0..self.rows) |p| temp.set(p, r, try R.div(work.get(p, j), try R.check(c)));
                    r += 1;
                }
            } else {
                for (0..self.cols) |j| {
                    if (r == cap) break;
                    const pivot = work.findPivot(r, j, 0) orelse continue;
                    work.swapRows(r, pivot);
                    const diag = work.get(r, j);
                    for (work.row(r)[j..]) |*v| v.* = try R.div(v.*, diag);
                    for (0..self.rows) |i| {
                        temp.set(i, r, self.get(i, j));
                        if (i == r) continue;
                        const c = work.get(i, j);
                        for (work.row(i)[j..], work.row(r)[j..]) |*v, x| v.* = try R.sub(v.*, try R.mul(c, x));
                    }
                    r += 1;
                }
            }
            var u = try init(a, self.rows, r);
            errdefer u.deinit();
            var v = try init(a, r, self.cols);
            errdefer v.deinit();
            for (0..self.rows) |i| @memcpy(u.row(i), temp.row(i)[0..r]);
            for (0..r) |i| {
                if (R.approximate) {
                    for (0..self.rows) |k| {
                        const c = R.conj(u.get(k, i));
                        for (v.row(i), self.row(k)) |*y, x| y.* = try R.add(y.*, try R.mul(c, x));
                    }
                } else @memcpy(v.row(i), work.row(i));
            }
            return .{ .u = u, .v = v };
        }
    };
}
test "non-contiguous pivots, determinant sign and cut rank by characteristic" {
    const a = std.testing.allocator;
    var x = try Matrix(i64).fromSlice(a, 3, 4, &.{ 0, 0, 2, 3, 0, 4, 3, 1, 0, 2, 1, 0 });
    defer x.deinit();
    try std.testing.expectEqual(3, try x.rank(a));
    var y = try x.submatrix(a, &.{ 0, 1, 2 }, &.{ 1, 2, 3 });
    defer y.deinit();
    try std.testing.expectEqual(-2, try y.determinant(a));
    const F = alg.PrimeField(2);
    var z = try Matrix(F).init(a, 3, 3);
    defer z.deinit();
    for (z.data, y.data) |*v, n| v.* = F.int(n);
    try std.testing.expectEqual(2, try z.rank(a));
    try std.testing.expectEqual(F.zero, try z.determinant(a));
    var empty = try Matrix(i32).init(a, 0, 0);
    defer empty.deinit();
    try std.testing.expectEqual(1, try empty.determinant(a));
}
test "field solve and Kronecker product" {
    const a = std.testing.allocator;
    inline for (.{ alg.Rational, alg.PrimeField(13), f64, alg.Complex }) |K| {
        const R = alg.Ops(K);
        const M = Matrix(K);
        const two = try R.add(R.one, R.one);
        var x = try M.fromSlice(a, 2, 2, &.{ R.zero, two, R.one, R.one });
        defer x.deinit();
        var y = try x.inverse(a);
        defer y.deinit();
        var prod = try x.mul(a, y);
        defer prod.deinit();
        var id = try M.identity(a, 2);
        defer id.deinit();
        try std.testing.expect(prod.eql(id));
        var k = try x.kronecker(a, y);
        defer k.deinit();
        try std.testing.expectEqual(4, try k.rank(a));
        try std.testing.expect(R.eql(R.one, try k.determinant(a)));
    }
}
test "rank tolerance and error paths" {
    const a = std.testing.allocator;
    var x = try Matrix(f64).fromSlice(a, 2, 2, &.{ 1, 2, 0, 1e-16 });
    defer x.deinit();
    try std.testing.expectEqual(1, try x.rankTol(a, 1e-12));
    try std.testing.expectEqual(2, try x.rank(a));
    x.set(1, 1, 0);
    try std.testing.expectError(error.Singular, x.inverse(a));
    x.set(0, 0, math.nan(f64));
    try std.testing.expectError(error.NonFinite, x.rank(a));
}

test "rank factors retain original pivot columns or have orthonormal image" {
    const a = std.testing.allocator;
    const Q = alg.Rational;
    var x = try Matrix(Q).fromSlice(a, 3, 4, &.{ Q.zero, Q.zero, Q.int(2), Q.one, Q.zero, Q.int(3), Q.one, Q.int(2), Q.zero, Q.int(3), Q.int(3), Q.int(3) });
    defer x.deinit();
    var f = try x.rankFactor(a, 0);
    defer f.deinit();
    try std.testing.expectEqual(2, f.u.cols);
    var y = try f.u.mul(a, f.v);
    defer y.deinit();
    try std.testing.expect(y.eql(x));
    var m = try Matrix(alg.Complex).init(a, x.rows, x.cols);
    defer m.deinit();
    for (m.data, x.data) |*dst, c| dst.* = .init(c.toFloat(), -2 * c.toFloat());
    var orth = try m.rankFactor(a, 1e-12);
    defer orth.deinit();
    try std.testing.expectEqual(2, orth.u.cols);
    var prod = try orth.u.mul(a, orth.v);
    defer prod.deinit();
    for (prod.data, m.data) |p, b| try std.testing.expect(alg.Ops(alg.Complex).abs(p.sub(b)) < 1e-12);
    for (0..2) |j| for (0..2) |k| {
        var v = alg.Complex.init(0, 0);
        for (0..3) |i| v = v.add(orth.u.get(i, j).conjugate().mul(orth.u.get(i, k)));
        try std.testing.expectApproxEqAbs(@as(f64, @floatFromInt(@intFromBool(j == k))), v.re, 1e-12);
        try std.testing.expectApproxEqAbs(@as(f64, 0), v.im, 1e-12);
    };
    @memset(x.data, Q.zero);
    var z = try x.rankFactor(a, 0);
    defer z.deinit();
    try std.testing.expectEqual(0, z.u.cols);
}
