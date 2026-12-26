//! Appendix B.1–2. Signed block factorization and finite spectral bounds.
const std = @import("std");
const alg = @import("algebra.zig");
const comb = @import("combinatorics.zig");
const exterior = @import("exterior.zig");
const geo = @import("geometry.zig");
const layout = @import("layout.zig");
const Matrix = @import("matrix.zig").Matrix;
const Tensor = @import("tensor.zig").Tensor;
const Allocator = std.mem.Allocator;
const math = std.math;
const finite = alg.Ops(f64).check;

fn asFloat(n: usize) f64 {
    return @floatFromInt(n);
}

/// Lexicographic index of the disjoint union of the two subsets.
/// The first colors are 0..n and the second colors are n..n+m.
/// Scratch space of length k+l suffices.
pub fn spliceIndex(n: usize, m: usize, k: usize, l: usize, left: usize, right: usize, scratch: []usize) !usize {
    if (k > n or l > m) return error.InvalidDegree;
    const total = try math.add(usize, n, m);
    if (scratch.len < k + l) return error.InvalidShape;
    try comb.subset(n, left, scratch[0..k]);
    try comb.subset(m, right, scratch[k..][0..l]);
    for (scratch[k..][0..l]) |*i| i.* += n;
    return comb.subsetIndex(total, scratch[0 .. k + l]);
}

/// Reconstruct T_(n+m)(d) from smaller signed tensor products. Each
/// output position has exactly one degree table, so additions never
/// mix coefficients. Intended for exact checks on small instances.
pub fn reassemble(comptime K: type, a: Allocator, v: Matrix(K), n: usize, m: usize, d: []const usize) !Tensor(K) {
    if (n == 0 or m == 0 or v.cols == 0 or d.len != v.cols) return error.InvalidShape;
    const R = alg.Ops(K);
    const total = try math.add(usize, n, m);
    const dims = try a.alloc(usize, d.len);
    defer a.free(dims);
    var count: usize = 0;
    var largest: usize = 0;
    for (d, dims) |k, *u| {
        if (k > total) return error.InvalidDegree;
        u.* = try comb.binomial(total, k);
        count = try math.add(usize, count, k);
        largest = @max(largest, k);
    }
    var out = try Tensor(K).init(a, dims);
    errdefer out.deinit();
    if (count != try math.mul(usize, v.rows, total)) return out;
    const arena_mem = try a.alloc(usize, try math.mul(usize, 5, d.len));
    defer a.free(arena_mem);
    const first = arena_mem[0..d.len];
    const second = arena_mem[d.len..][0..d.len];
    const left = arena_mem[2 * d.len ..][0..d.len];
    const right = arena_mem[3 * d.len ..][0..d.len];
    const dest = arena_mem[4 * d.len ..];
    const scratch = try a.alloc(usize, largest);
    defer a.free(scratch);
    // max(0,d_i-m) ≤ k_i ≤ min(d_i,n). Given k, l=d-k.
    for (d, dims) |k, *u| u.* = @min(k, n) - (k -| m) + 1;
    const left_count = try math.mul(usize, v.rows, n);
    for (0..try layout.size(dims)) |table| {
        try layout.decode(dims, table, first);
        var sum: usize = 0;
        for (first, second, d) |*k, *l, h| {
            k.* += h -| m;
            l.* = h - k.*;
            sum += k.*;
        }
        if (sum != left_count) continue;
        var x = try exterior.sector(K, a, v, n, first);
        defer x.deinit();
        if (x.supportSize() == 0) continue;
        var y = try exterior.sector(K, a, v, m, second);
        defer y.deinit();
        const negative = try exterior.splitSign(first, second) < 0;
        for (x.data, 0..) |p, i| {
            if (R.eql(p, R.zero)) continue;
            try layout.decode(x.dims, i, left);
            for (y.data, 0..) |q, j| {
                if (R.eql(q, R.zero)) continue;
                try layout.decode(y.dims, j, right);
                for (first, second, left, right, dest) |k, l, u, w, *r| {
                    r.* = try spliceIndex(n, m, k, l, u, w, scratch);
                }
                const c = try R.mul(p, q);
                try out.set(dest, if (negative) try R.neg(c) else c);
            }
        }
    }
    return out;
}

pub const Bounds = struct { lower: f64, upper: f64 };

/// M_(j*n) conditional on M_n and the width of the spectral flat.
pub fn multiples(source: exterior.Maximum, width: f64, j: usize) !Bounds {
    if (j == 0) return error.InvalidParameter;
    _ = try math.mul(usize, j, source.n);
    const gap = try exterior.finiteGap(source.columns, width, source.n);
    const lower = try finite(asFloat(j) * source.value);
    return .{ .lower = lower, .upper = try finite(asFloat(j) * (source.value + gap)) };
}

/// Upper bound on M_n by moving all sites to the first one and using
/// dim Λ^k(K^n) ≤ 2^n. Applies to full row rank systems.
pub fn transportBound(comptime d: usize, rank: usize, n: usize, points: []const [d]f64, scores: []const f64) !f64 {
    if (n == 0 or points.len == 0 or scores.len != points.len or rank > points.len) return error.InvalidShape;
    const E = geo.Euclidean(d);
    try E.validate(points);
    var hi: f64 = -math.inf(f64);
    var length: f64 = 0;
    for (scores, points) |t, x| {
        hi = @max(hi, try finite(t));
        length += E.dist(x, points[0]);
    }
    return finite(asFloat(n) * (math.ln2 * length + asFloat(rank) * hi));
}

/// Given an upper bound for M_n (e.g. nF), return the corresponding
/// upper bound for P of a minor tensor of A ⊗ I_n. The zero tensor
/// has log-price −∞. Scores are ordered by [I | A].
pub fn minorBound(n: usize, rows: []const usize, cols: []const usize, scores: []const f64, upper: f64) !f64 {
    if (n == 0 or scores.len != try math.add(usize, rows.len, cols.len) or scores.len == 0) return error.InvalidShape;
    var bound = try finite(upper);
    for (rows, scores[0..rows.len]) |k, t| {
        if (k > n) return error.InvalidDegree;
        bound -= asFloat(n - k) * try finite(t);
    }
    for (cols, scores[rows.len..]) |k, t| {
        if (k > n) return error.InvalidDegree;
        bound -= asFloat(k) * try finite(t);
    }
    return finite(bound);
}

pub fn nats(bits: f64) !f64 {
    return finite(bits * math.ln2);
}

pub fn bitsFromNats(x: f64) !f64 {
    return finite(x / math.ln2);
}

test "B.2 signed block assembly over the integers and in characteristic two" {
    const t = std.testing;
    const a = t.allocator;
    inline for (.{ i64, alg.PrimeField(2) }) |K| {
        const o = alg.Ops(K).one;
        const z = alg.Ops(K).zero;
        var v = try Matrix(K).fromSlice(a, 2, 3, &.{ o, z, o, z, o, o });
        defer v.deinit();
        for (0..64) |j| {
            const degrees = [_]usize{ j % 4, j / 4 % 4, j / 16 };
            var direct = try exterior.sector(K, a, v, 3, &degrees);
            defer direct.deinit();
            for (1..3) |n| {
                var assembled = try reassemble(K, a, v, n, 3 - n, &degrees);
                defer assembled.deinit();
                try t.expect(direct.eql(assembled));
            }
        }
        try t.expectError(error.InvalidDegree, reassemble(K, a, v, 1, 2, &.{ 0, 0, 4 }));
        try t.expectError(error.InvalidShape, reassemble(K, a, v, 0, 2, &.{ 0, 0, 1 }));
    }
    var buf: [4]usize = undefined;
    try t.expectEqual(try comb.subsetIndex(6, &.{ 1, 2, 3, 5 }), try spliceIndex(3, 3, 2, 2, 2, 1, &buf));
    try t.expectError(error.InvalidShape, spliceIndex(3, 3, 3, 3, 0, 0, &buf));
    try t.expectError(error.InvalidIndex, spliceIndex(3, 3, 1, 2, 3, 1, &buf));
    try t.expectError(error.Overflow, spliceIndex(math.maxInt(usize), 1, 0, 0, 0, 0, &buf));
}

test "B.1–2 score units, transport and bounds for a doubled block" {
    const t = std.testing;
    const a = t.allocator;
    var v = try Matrix(i64).fromSlice(a, 1, 2, &.{ 1, 1 });
    defer v.deinit();
    var degrees: [2]usize = undefined;
    const cut = exterior.CutPrice{ .left = &.{0}, .distance = 1.0 };
    const scores = &[_]f64{ -2, -1 };
    const two = try exterior.finiteMaximum(i64, a, v, 2, scores, cut, &degrees);
    const four = try exterior.rankOnePair(1, -2, -1, 4);
    const window = try multiples(two, 1, 2);
    try t.expect(window.lower <= four.maximum and four.maximum <= window.upper);
    try t.expect(try transportBound(1, 1, 4, &.{ .{0}, .{1} }, scores) >= four.maximum);
    const bound = try minorBound(2, &.{2 - degrees[0]}, degrees[1..], scores, two.value);
    try t.expectApproxEqAbs(two.price, bound, 1e-14);
    try t.expectEqual(-1.0, try bitsFromNats(try nats(-1)));
    try t.expectError(error.InvalidDegree, minorBound(2, &.{3}, &.{1}, scores, two.value));
    try t.expectError(error.InvalidParameter, multiples(two, 1, 0));
    try t.expectError(error.InvalidShape, transportBound(0, 2, 1, &.{.{}}, &.{1}));
}
