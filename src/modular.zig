//! Finite witnesses for the dyadic comparison of §5 and precision arithmetic.
//! A single witness concerns one n. It does not decide the asymptotic preorder.
const std = @import("std");
const alg = @import("algebra.zig");
const D = alg.Dyadic;
const Matrix = @import("matrix.zig").Matrix;
const Tensor = @import("tensor.zig").Tensor;
const Allocator = std.mem.Allocator;
const math = std.math;

pub const Split = struct { high: D, low: D };

/// Balanced split at the lattice 2^level Z. Ties choose the even quotient.
pub fn split(x: D, level: i32) !Split {
    const shift = @as(i64, level) - x.exp;
    if (x.m == 0 or shift <= 0) return .{ .high = x, .low = .zero };
    if (shift > 127) return .{ .high = .zero, .low = x };
    const step = @as(i256, 1) << @intCast(shift);
    const q = @divFloor(@as(i256, x.m), step);
    const twice = 2 * @mod(@as(i256, x.m), step);
    const up = twice > step or (twice == step and (q & 1) != 0);
    const result = try D.init(@intCast(q + @as(i256, @intFromBool(up))), level);
    return .{ .high = result, .low = try x.sub(result) };
}

pub fn small(x: D, level: i64) bool {
    const ceil = x.logAbsCeil() orelse return true;
    return @as(i128, ceil) + level <= 0;
}

/// Compare a difference without forcing a common denominator between its
/// high and low parts. Ignores the integral multiples only after splitting.
pub fn congruent(x: D, y: D, level: i32) !bool {
    if (level < 1) return error.InvalidPrecision;
    const a = try split(x, level);
    const b = try split(y, level);
    const r = try split(try a.low.sub(b.low), level);
    return small(r.low, level);
}

pub const Witness = struct {
    /// One term per direct copy of Y^n. Every term is a list of local matrices.
    maps: []const []const Matrix(D),
    n: u32,
    rate: u32,
    /// Integer budget on log₂(number of copies). Choose floor(ε n).
    copy_bits: u32,
    /// Bound for the maximum dyadic height of any local entry.
    height: u32,

    pub const Result = struct {
        level: i32,
        max_height: u32,
        max_low_log: ?i64,
        copies: usize,
    };

    pub const Certificate = @import("wide_witness.zig").Certificate;

    /// Unbounded mantissas. Returns both error tensors in the powered
    /// layout, even when their exponents are too far apart to add densely.
    pub fn checkWide(w: Witness, a: Allocator, x: Tensor(D), y: Tensor(D), max_ops: u128) !Certificate {
        return @import("wide_witness.zig").check(a, w, x, y, max_ops);
    }

    /// Check all local heights and the sum of the restrictions independently.
    /// On failure report the violated hypothesis, with no floating point tests.
    pub fn check(w: Witness, a: Allocator, x: Tensor(D), y: Tensor(D)) !Result {
        if (x.dims.len < 2 or x.dims.len != y.dims.len) return error.InvalidShape;
        if (w.n == 0 or w.rate == 0) return error.InvalidPrecision;
        if (w.copy_bits < @bitSizeOf(usize) and w.maps.len > (@as(usize, 1) << @intCast(w.copy_bits)))
            return error.CopyBudgetExceeded;
        const level = math.cast(i32, @as(u64, w.n) * w.rate) orelse return error.Overflow;
        var got: u32 = 0;
        for (w.maps) |term| {
            if (term.len != x.dims.len) return error.InvalidShape;
            for (term) |m| for (m.data) |v| {
                got = @max(got, v.height());
            };
        }
        if (got > w.height) return error.HeightExceeded;
        var target = try x.power(a, w.n);
        defer target.deinit();
        var source = try y.power(a, w.n);
        defer source.deinit();
        // Work modulo the upper lattice after each add to avoid large high terms.
        for (target.data) |*v| v.* = (try split(v.*, level)).low;
        for (w.maps) |term| {
            var z = try source.restrict(a, term);
            defer z.deinit();
            if (!z.sameShape(target)) return error.InvalidShape;
            for (target.data, z.data) |*v, c| {
                const b = (try split(c, level)).low;
                v.* = (try split(try v.sub(b), level)).low;
            }
        }
        var max_log: ?i64 = null;
        for (target.data) |v| {
            if (!small(v, level)) return error.Inaccurate;
            if (v.logAbsCeil()) |log| max_log = @max(max_log orelse log, log);
        }
        return .{ .level = level, .max_height = got, .max_low_log = max_log, .copies = w.maps.len };
    }
};

/// Expand a whole table into signed binary digit tables (§5.3 and §9).
/// Each nonzero plane has one common exponent and digits in {0,±1}.
pub const Planes = struct {
    allocator: Allocator,
    exponents: []const i32,
    digits: []const i8,
    width: usize,

    pub fn deinit(p: *Planes) void {
        p.allocator.free(p.exponents);
        p.allocator.free(p.digits);
        p.* = undefined;
    }

    pub fn init(a: Allocator, entries: []const D) !Planes {
        var set = std.AutoHashMap(i32, void).init(a);
        defer set.deinit();
        for (entries) |x| {
            var bits = @abs(x.m);
            while (bits != 0) : (bits &= bits - 1) {
                const e = try math.add(i32, x.exp, @ctz(bits));
                try set.put(e, {});
            }
        }
        const exponents = try a.alloc(i32, set.count());
        errdefer a.free(exponents);
        var it = set.keyIterator();
        for (exponents) |*v| v.* = it.next().?.*;
        std.mem.sort(i32, exponents, {}, std.sort.asc(i32));
        const digits = try a.alloc(i8, try math.mul(usize, entries.len, exponents.len));
        for (exponents, 0..) |e, i| for (entries, 0..) |x, j| {
            const diff = @as(i64, e) - x.exp;
            const present = diff >= 0 and diff < 128 and (@abs(x.m) >> @intCast(diff)) & 1 == 1;
            digits[i * entries.len + j] = if (!present) 0 else if (x.m < 0) -1 else 1;
        };
        return .{ .allocator = a, .exponents = exponents, .digits = digits, .width = entries.len };
    }

    pub fn plane(p: Planes, i: usize) []const i8 {
        return p.digits[i * p.width ..][0..p.width];
    }
    pub fn recover(p: Planes, j: usize) !D {
        if (j >= p.width) return error.InvalidIndex;
        var r = D.zero;
        for (p.exponents, 0..) |e, i| r = try r.add(try D.init(p.plane(i)[j], e));
        return r;
    }
};

/// Scalar entry z + high + low. Tensors use one such expansion per entry.
pub const Triple = struct {
    pub const zero: Triple = .{};
    z: D = .zero,
    high: D = .zero,
    low: D = .zero,
    pub fn total(t: Triple) !D {
        return (try t.z.add(t.high)).add(t.low);
    }
    pub fn valid(t: Triple, level: i32) bool {
        return level > 0 and t.high.multiple(level) and small(t.low, level);
    }
};

/// OpenAI Robust.Table.trim on one coordinate, with integral row exponents.
/// Each row sum is controlled before any high columns are removed.
pub const Table = struct {
    entries: []const D,
    row_exp: []const i32,
    col_exp: []const i32,

    pub fn trim(t: Table, level: i32, row_bits: u32) !Triple {
        if (level < 1) return error.InvalidPrecision;
        if (t.entries.len != try math.mul(usize, t.row_exp.len, t.col_exp.len)) return error.InvalidShape;
        if (row_bits < @bitSizeOf(usize) and t.row_exp.len > (@as(usize, 1) << @intCast(row_bits))) return error.CopyBudgetExceeded;
        var result = Triple{};
        for (t.row_exp, 0..) |e, i| {
            const row = t.entries[i * t.col_exp.len ..][0..t.col_exp.len];
            var sum = D.zero;
            for (row, t.col_exp) |v, d| {
                if (!v.multiple(d)) return error.NotDivisible;
                sum = try sum.add(v);
            }
            if (!small(sum, e)) return error.InvalidRowBound;
            if (e > @as(i64, level) + row_bits) {
                result.low = try result.low.add(sum);
                continue;
            }
            for (row, t.col_exp) |v, d| {
                if (d > level) result.high = try result.high.add(v) else result.z = try result.z.add(v);
            }
        }
        return result;
    }
};

pub const Factor = struct { entry: Triple, width: usize };
fn plusMul(x: *D, y: D, z: D) !void {
    x.* = try x.add(try y.mul(z));
}

/// Corollary 5.11 and Lemma 9.2. Dynamic programming over total correction
/// weights. First use Z+G intact outside each low set. Only the second pass
/// separates high columns, so a discarded low term never sees an isolated G.
pub fn truncateProduct(a: Allocator, factors: []const Factor, low_cap: usize, high_cap: usize) !Triple {
    var sum: usize = 0;
    for (factors) |f| {
        if (f.width == 0) return error.InvalidParameter;
        sum = try math.add(usize, sum, f.width);
    }
    const l = try math.add(usize, @min(sum, low_cap), 1);
    const h = try math.add(usize, @min(sum, high_cap), 1);
    const stride = try math.add(usize, h, 1);
    const size = try math.mul(usize, l, stride);
    const buf = try a.alloc(D, try math.mul(usize, size, 2));
    defer a.free(buf);
    var prev = buf[0..size];
    var next = buf[size..];
    @memset(prev, .zero);
    prev[0] = .one;
    for (factors) |f| {
        @memset(next, .zero);
        const other = try f.entry.z.add(f.entry.high);
        for (0..l + 1) |i| {
            try plusMul(&next[i], prev[i], other);
            try plusMul(&next[@min(l, i +| f.width)], prev[i], f.entry.low);
        }
        std.mem.swap([]D, &prev, &next);
    }
    const lost = prev[l];
    @memset(prev, .zero);
    prev[0] = .one;
    for (factors) |f| {
        @memset(next, .zero);
        for (0..l) |i| for (0..stride) |j| {
            const x = prev[i * stride + j];
            if (x.m == 0) continue;
            try plusMul(&next[i * stride + j], x, f.entry.z);
            try plusMul(&next[i * stride + @min(h, j +| f.width)], x, f.entry.high);
            if (i +| f.width < l) try plusMul(&next[(i + f.width) * stride + j], x, f.entry.low);
        };
        std.mem.swap([]D, &prev, &next);
    }
    var result = Triple{ .low = lost };
    for (prev, 0..) |x, i| {
        if (i % stride == h) result.high = try result.high.add(x) else result.z = try result.z.add(x);
    }
    return result;
}

test "balanced split, negative ties and both error scales" {
    const t = std.testing;
    for (0..300) |j| {
        const x = try D.init(@as(i128, @intCast(j)) - 150, -3);
        for (0..10) |k| {
            const parts = try split(x, @intCast(k));
            try t.expect(parts.high.multiple(@intCast(k)));
            try t.expect(small(parts.low, 1 - @as(i64, @intCast(k))));
            try t.expect(x.eql(try parts.low.add(parts.high)));
        }
    }
    try t.expect((try split(try D.init(-6, 0), 2)).high.eql(try D.init(-8, 0)));
    try t.expect(try congruent(.pow2(50_000), .pow2(-50_000), 40_000));
    try t.expect(!try congruent(.pow2(2), .pow2(-10), 4));
}
test "dyadic witness rejects false precision, height and copy counts" {
    const a = std.testing.allocator;
    const M = Matrix(D);
    var x = try Tensor(D).fromSlice(a, &.{ 2, 2 }, &.{ .one, .zero, .zero, .one });
    defer x.deinit();
    var id = try M.identity(a, 4);
    defer id.deinit();
    const term = &[_]M{ id, id };
    var w = Witness{ .maps = &.{term}, .n = 2, .rate = 4, .height = 0, .copy_bits = 0 };
    try std.testing.expectEqual(8, (try w.check(a, x, x)).level);
    w.maps = &.{ term, term };
    try std.testing.expectError(error.CopyBudgetExceeded, w.check(a, x, x));
    w.maps = &.{term};
    id.set(0, 1, .pow2(-10));
    try std.testing.expectError(error.HeightExceeded, w.check(a, x, x));
    w.height = 10;
    _ = try w.check(a, x, x);
    id.set(0, 1, .pow2(-2));
    try std.testing.expectError(error.Inaccurate, w.check(a, x, x));
}
test "signed digit planes with widely separated exponents" {
    const xs = &[_]D{ .zero, try D.init(-21, 2), try D.init(7, -3), .pow2(50000) };
    var p = try Planes.init(std.testing.allocator, xs);
    defer p.deinit();
    for (xs, 0..) |x, j| try std.testing.expect((try p.recover(j)).eql(x));
}
test "Robust.Table respects cancellation in the discarded row" {
    const t = std.testing;
    const v = try D.init(-1, 90);
    const table = Table{ .entries = &.{ try D.init(-15, 0), .pow2(4), v, .pow2(90) }, .row_exp = &.{ 0, 8 }, .col_exp = &.{ 0, 4 } };
    const parts = try table.trim(3, 1);
    try t.expect(parts.valid(3));
    try t.expect(parts.high.eql(.pow2(4)));
    try t.expect(parts.low.eql(.zero));
    try t.expect((try parts.total()).eql(.one));
}
test "low truncation groups Z+G before high expansion" {
    const t = std.testing;
    const factor = Factor{ .width = 1, .entry = .{ .z = try D.init(-255, 0), .high = .pow2(8), .low = .pow2(-10) } };
    const pair = [_]Factor{factor} ** 2;
    const x = try truncateProduct(t.allocator, &pair, 0, 0);
    try t.expect(x.z.eql(try D.init(255 * 255, 0)));
    try t.expect(x.low.eql(try D.init(2049, -20)));
    try t.expect(x.valid(8));
    const all = try truncateProduct(t.allocator, &pair, 2, 2);
    try t.expect(x.high.multiple(8) and all.high.m == 0 and all.low.m == 0);
    try t.expect((try x.total()).eql(all.z));
    const product = try alg.Ops(D).pow(try factor.entry.total(), 2);
    try t.expect(product.eql(all.z));
}
