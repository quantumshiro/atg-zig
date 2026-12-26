//! Explicit sums of local restrictions (§§3, 5, 6). One term corresponds
//! to a direct copy of the input. Coefficients belong to the local maps.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const alg = @import("algebra.zig");
const D = alg.Dyadic;
const Q = alg.Rational;
const Matrix = @import("matrix.zig").Matrix;
const Tensor = @import("tensor.zig").Tensor;
const layout = @import("layout.zig");
const Witness = @import("modular.zig").Witness;

pub fn Maps(comptime K: type) type {
    const M = Matrix(K);
    const R = alg.Ops(K);
    const T = Tensor(K);
    return struct {
        const Self = @This();
        allocator: Allocator,
        local: []M,
        terms: [][]M,
        initialized: usize = 0,

        fn allocate(a: Allocator, copies: usize, sites: usize) !Self {
            if (copies == 0 or sites == 0) return error.EmptySet;
            const maps = try a.alloc(M, try math.mul(usize, copies, sites));
            errdefer a.free(maps);
            const terms = try a.alloc([]M, copies);
            for (terms, 0..) |*t, i| t.* = maps[i * sites ..][0..sites];
            return .{ .allocator = a, .local = maps, .terms = terms };
        }
        fn take(self: *Self, m: M) void {
            self.local[self.initialized] = m;
            self.initialized += 1;
        }
        pub fn deinit(self: *Self) void {
            for (self.local[0..self.initialized]) |*m| m.deinit();
            self.allocator.free(self.local);
            self.allocator.free(self.terms);
            self.* = undefined;
        }
        pub fn init(a: Allocator, terms: []const []const M) !Self {
            if (terms.len == 0) return error.EmptySet;
            var out = try allocate(a, terms.len, terms[0].len);
            errdefer out.deinit();
            for (terms) |term| {
                if (term.len != terms[0].len) return error.InvalidShape;
                for (term, terms[0]) |m, expected| {
                    if (m.rows == 0 or m.cols == 0 or m.rows != expected.rows or m.cols != expected.cols) return error.InvalidShape;
                    out.take(try m.clone(a));
                }
            }
            return out;
        }

        pub fn apply(self: Self, a: Allocator, y: T) !T {
            var out = try y.restrict(a, self.terms[0]);
            errdefer out.deinit();
            for (self.terms[1..]) |term| {
                var next = try y.restrict(a, term);
                defer next.deinit();
                if (!next.sameShape(out)) return error.InvalidShape;
                for (out.data, next.data) |*v, c| v.* = try R.add(v.*, c);
            }
            return out;
        }

        /// Construct x from copies of the unit coordinate of y. In
        /// particular this supplies all leftover factors at a block boundary.
        pub fn coordinate(a: Allocator, x: T, y: T) !Self {
            if (x.dims.len != y.dims.len) return error.InvalidShape;
            const pos = for (y.data, 0..) |v, i| {
                if (R.eql(v, R.one)) break i;
            } else return error.NoUnit;
            const ix = try a.alloc(usize, x.dims.len);
            defer a.free(ix);
            const iy = try a.alloc(usize, y.dims.len);
            defer a.free(iy);
            try layout.decode(y.dims, pos, iy);
            const size = x.supportSize();
            var out = try allocate(a, @max(1, size), x.dims.len);
            errdefer out.deinit();
            for (x.data, 0..) |v, i| {
                if (R.eql(v, R.zero) and (size != 0 or i != 0)) continue;
                try layout.decode(x.dims, i, ix);
                for (x.dims, y.dims, 0..) |r, c, j| {
                    var m = try M.init(a, r, c);
                    m.set(ix[j], iy[j], if (j == 0) v else R.one);
                    out.take(m);
                }
            }
            return out;
        }
        const Pairing = enum { compose, product };
        fn combine(self: Self, a: Allocator, other: Self, comptime mode: Pairing) !Self {
            const n = self.terms[0].len;
            if (n != other.terms[0].len) return error.InvalidShape;
            var out = try allocate(a, try math.mul(usize, self.terms.len, other.terms.len), n);
            errdefer out.deinit();
            for (self.terms) |outer| for (other.terms) |inner| {
                for (outer, inner) |u, v| out.take(try switch (mode) {
                    .compose => u.mul(a, v),
                    .product => u.kronecker(a, v),
                });
            };
            return out;
        }
        /// Apply inner first. All pairs of direct copies are retained.
        pub fn compose(self: Self, a: Allocator, inner: Self) !Self {
            return self.combine(a, inner, .compose);
        }
        pub fn product(self: Self, a: Allocator, other: Self) !Self {
            return self.combine(a, other, .product);
        }
        /// Simultaneous direct sum. Unused blocks in the shorter list get
        /// zero maps, so the number of copies is the larger multiplicity.
        pub fn directSum(self: Self, a: Allocator, other: Self) !Self {
            const n = self.terms[0].len;
            if (n != other.terms[0].len) return error.InvalidShape;
            const count = @max(self.terms.len, other.terms.len);
            var out = try allocate(a, count, n);
            errdefer out.deinit();
            for (0..count) |i| for (self.terms[0], other.terms[0], 0..) |x, y, j| {
                var m = try M.init(a, try math.add(usize, x.rows, y.rows), try math.add(usize, x.cols, y.cols));
                if (i < self.terms.len) for (0..x.rows) |k| @memcpy(m.row(k)[0..x.cols], self.terms[i][j].row(k));
                if (i < other.terms.len) for (0..y.rows) |k| @memcpy(m.row(x.rows + k)[x.cols..], other.terms[i][j].row(k));
                out.take(m);
            };
            return out;
        }

        /// Includes insertion of trivial sites via empty groups.
        pub fn group(self: Self, a: Allocator, groups: []const usize, count: usize) !Self {
            if (groups.len != self.terms[0].len) return error.InvalidShape;
            for (groups) |g| if (g >= count) return error.InvalidIndex;
            var out = try allocate(a, self.terms.len, count);
            errdefer out.deinit();
            for (self.terms) |term| for (0..count) |g| {
                var m = try M.identity(a, 1);
                errdefer m.deinit();
                for (term, groups) |u, i| {
                    if (i != g) continue;
                    const next = try m.kronecker(a, u);
                    m.deinit();
                    m = next;
                }
                out.take(m);
            };
            return out;
        }

        pub fn power(self: Self, a: Allocator, n: usize) !Self {
            var out = try allocate(a, 1, self.terms[0].len);
            errdefer out.deinit();
            for (self.terms[0]) |_| out.take(try M.identity(a, 1));
            var k = n;
            var base = try init(a, self.terms);
            defer base.deinit();
            while (k > 0) {
                if (k & 1 != 0) {
                    const next = try out.product(a, base);
                    out.deinit();
                    out = next;
                }
                k >>= 1;
                if (k != 0) {
                    const next = try base.product(a, base);
                    base.deinit();
                    base = next;
                }
            }
            return out;
        }
    };
}

/// Round once after taking the exact power. Error is checked separately
/// at the requested rate by Witness.check.
pub fn roundedPower(a: Allocator, maps: Maps(Q), n: u32, bits: u7) !Maps(D) {
    if (n == 0) return error.InvalidParameter;
    var power = try maps.power(a, n);
    defer power.deinit();
    var out = try Maps(D).allocate(a, power.terms.len, power.terms[0].len);
    errdefer out.deinit();
    for (power.local) |m| {
        var rounded = try Matrix(D).init(a, m.rows, m.cols);
        errdefer rounded.deinit();
        for (m.data, rounded.data) |q, *v| v.* = try q.roundBinary(bits);
        out.take(rounded);
    }
    return out;
}

/// The returned witness borrows the matrices owned by maps.
pub fn witness(maps: Maps(D), n: u32, rate: u32) Witness {
    var height: u32 = 0;
    for (maps.local) |m| for (m.data) |v| {
        height = @max(height, v.height());
    };
    return .{ .maps = maps.terms, .n = n, .rate = rate, .copy_bits = math.log2_int_ceil(usize, maps.terms.len), .height = height };
}

test "rational restrictions become verifiable dyadic comparisons at finite power" {
    const a = std.testing.allocator;
    var u = try Matrix(Q).fromSlice(a, 1, 1, &.{try Q.init(1, 3)});
    defer u.deinit();
    var v = try Matrix(Q).identity(a, 1);
    defer v.deinit();
    var m = try Maps(Q).init(a, &.{&.{ u, v }});
    defer m.deinit();
    var x = try Tensor(D).fromSlice(a, &.{ 1, 1 }, &.{D.one});
    defer x.deinit();
    var y = try Tensor(D).fromSlice(a, &.{ 1, 1 }, &.{try D.init(3, 0)});
    defer y.deinit();
    var power = try roundedPower(a, m, 3, 18);
    defer power.deinit();
    const res = try witness(power, 3, 4).check(a, x, y);
    try std.testing.expect(res.max_height <= 18);
    var coarse = try roundedPower(a, m, 3, 4);
    defer coarse.deinit();
    try std.testing.expectError(error.Inaccurate, witness(coarse, 3, 4).check(a, x, y));
}

fn exercise(a: Allocator) !void {
    const T = Tensor(i64);
    const L = Maps(i64);
    var x = try T.fromSlice(a, &.{ 2, 2 }, &.{ 0, 1, -3, 0 });
    defer x.deinit();
    var y = try T.fromSlice(a, &.{ 2, 1 }, &.{ 1, 2 });
    defer y.deinit();
    var z = try T.fromSlice(a, &.{ 1, 1 }, &.{1});
    defer z.deinit();
    var m = try L.coordinate(a, x, y);
    defer m.deinit();
    var w = try L.coordinate(a, y, z);
    defer w.deinit();
    var c = try m.compose(a, w);
    defer c.deinit();
    var result = try c.apply(a, z);
    defer result.deinit();
    try std.testing.expect(result.eql(x));
    var stacked = try c.directSum(a, w);
    defer stacked.deinit();
    var input = try z.directSum(a, z);
    defer input.deinit();
    var output = try x.directSum(a, y);
    defer output.deinit();
    var got = try stacked.apply(a, input);
    defer got.deinit();
    try std.testing.expect(got.eql(output));
    const groups = &[_]usize{ 1, 1 };
    var grouped = try stacked.group(a, groups, 3);
    defer grouped.deinit();
    var gi = try input.group(a, groups, 3);
    defer gi.deinit();
    var go = try output.group(a, groups, 3);
    defer go.deinit();
    var final = try grouped.apply(a, gi);
    defer final.deinit();
    try std.testing.expect(final.eql(go));
}

test "coordinate expansion, substitution, direct sums and grouping also unwind on allocation failure" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, exercise, .{});
}

/// D^e, capped only beyond twice every representable Rational numerator.
/// Above the cap the only possible high part is zero, and every nonzero
/// residual is already larger than 1/D^e.
fn cappedPower(radix: u32, e: u64) i512 {
    var p: i512 = 1;
    var i: u64 = 0;
    const cap: i512 = 1 << 129;
    while (i < e and p < cap) : (i += 1) p *= radix;
    return @min(cap, p);
}

/// Exact membership in D^level ℤ + [-D^(-level), D^(-level)].
pub fn nearLattice(x: Q, radix: u32, level: u64) !bool {
    if (radix < 2 or level == 0) return error.InvalidParameter;
    const p = cappedPower(radix, level);
    const step = p * x.den;
    const rem = @mod(@as(i512, x.num), step);
    return @min(rem, step - rem) * p <= x.den;
}

pub const EvenWitness = struct {
    maps: Maps(Q),
    radix: u32,
    height: u32,
    copy_bits: u32,
    n: u32,
    rate: u32,

    /// Finite form of the even-radix hypothesis in Lemma 5.4.
    pub fn check(self: EvenWitness, a: Allocator, x: Tensor(Q), y: Tensor(Q)) !void {
        if (self.radix < 2 or self.radix % 2 != 0 or self.n == 0 or self.rate == 0) return error.InvalidParameter;
        if (x.dims.len < 2 or x.dims.len != y.dims.len) return error.InvalidShape;
        for ([_]Tensor(Q){ x, y }) |t| for (t.data) |v| {
            if (v.den != 1) return error.NonIntegral;
        };
        if (math.log2_int_ceil(usize, self.maps.terms.len) > self.copy_bits) return error.CopyBudgetExceeded;
        const limit = cappedPower(self.radix, self.height);
        for (self.maps.local) |m| for (m.data) |v| {
            if (!v.multiple(self.radix, -@as(i64, self.height)) or @abs(v.num) > limit * v.den) return error.HeightExceeded;
        };
        var target = try x.power(a, self.n);
        defer target.deinit();
        var source = try y.power(a, self.n);
        defer source.deinit();
        var result = try self.maps.apply(a, source);
        defer result.deinit();
        if (!result.sameShape(target)) return error.InvalidShape;
        for (target.data, result.data) |u, v| {
            if (!try nearLattice(try u.sub(v), self.radix, @as(u64, self.n) * self.rate)) return error.Inaccurate;
        }
    }
    /// Recheck the output at the reduced rate rather than inferring it
    /// from a size estimate. The original term count remains unchanged.
    pub fn toDyadic(self: EvenWitness, a: Allocator, x: Tensor(Q), y: Tensor(Q), bits: u7) !Maps(D) {
        if (self.rate < 2) return error.InvalidPrecision;
        try self.check(a, x, y);
        var source = try Tensor(D).init(a, y.dims);
        defer source.deinit();
        var target = try Tensor(D).init(a, x.dims);
        defer target.deinit();
        for (source.data, y.data) |*v, u| v.* = try u.toDyadic();
        for (target.data, x.data) |*v, u| v.* = try u.toDyadic();
        var result = try roundedPower(a, self.maps, 1, bits);
        errdefer result.deinit();
        _ = try witness(result, self.n, self.rate - 1).check(a, target, source);
        return result;
    }
};

test "an even-radix comparison carries both errors through dyadic rounding" {
    const t = std.testing;
    const a = t.allocator;
    // 1 - (1 + 36 - 1/36) = -36 + 1/36.
    var x = try Tensor(Q).fromSlice(a, &.{ 1, 1 }, &.{Q.one});
    defer x.deinit();
    var m = try Matrix(Q).fromSlice(a, 1, 1, &.{try Q.init(1331, 36)});
    defer m.deinit();
    var u = try Matrix(Q).identity(a, 1);
    defer u.deinit();
    var maps = try Maps(Q).init(a, &.{&.{ m, u }});
    defer maps.deinit();
    var ex = EvenWitness{ .maps = maps, .radix = 6, .height = 3, .copy_bits = 0, .n = 1, .rate = 2 };
    var converted = try ex.toDyadic(a, x, x, 8);
    defer converted.deinit();
    try t.expectEqual(1, converted.terms.len);
    ex.height = 2;
    try t.expectError(error.HeightExceeded, ex.check(a, x, x));
    ex.radix = 3;
    try t.expectError(error.InvalidParameter, ex.check(a, x, x));
    try t.expect(try nearLattice(Q.zero, 10, 1000000));
    try t.expect(!try nearLattice(Q.one, 10, 1000000));
    try t.expect(!try nearLattice(try Q.init(-1330, 36), 6, 2));
}
