//! Appendix B. Determinant tensors and scored column matroids.
//! All scores and spectral values in this module use natural logarithms.
const std = @import("std");
const alg = @import("algebra.zig");
const comb = @import("combinatorics.zig");
const geo = @import("geometry.zig");
const gauss = @import("gaussian.zig");
const layout = @import("layout.zig");
const Matrix = @import("matrix.zig").Matrix;
const Tensor = @import("tensor.zig").Tensor;
const Allocator = std.mem.Allocator;
const math = std.math;
const finite = alg.Ops(f64).check;

/// Coefficient of the exterior tensor. Subsets are strictly increasing, colors
/// start at zero. The ambient ordered basis is color first, vector second.
pub fn coefficient(comptime K: type, a: Allocator, v: Matrix(K), n: usize, sets: []const []const usize) !K {
    const R = alg.Ops(K);
    if (n == 0 or v.cols == 0 or v.cols != sets.len) return error.InvalidShape;
    var count: usize = 0;
    var odd = false;
    for (sets, 0..) |s, i| {
        for (s, 0..) |color, k| {
            if (color >= n or (k != 0 and color <= s[k - 1])) return error.InvalidSubset;
            for (sets[0..i]) |prev| for (prev) |t| {
                if (t > color) odd = !odd;
            };
        }
        count = try math.add(usize, count, s.len);
    }
    if (count != try math.mul(usize, v.rows, n)) return R.zero;
    if (v.rows == 0) return R.one;
    var block = try Matrix(K).init(a, v.rows, v.rows);
    defer block.deinit();
    var result = if (odd) try R.neg(R.one) else R.one;
    for (0..n) |color| {
        var col: usize = 0;
        for (sets, 0..) |s, i| {
            if (!layout.contains(s, color)) continue;
            if (col == v.rows) return R.zero;
            for (0..v.rows) |j| block.set(j, col, v.get(j, i));
            col += 1;
        }
        if (col != v.rows) return R.zero;
        result = try R.mul(result, try block.determinant(a));
        if (R.eql(result, R.zero)) break;
    }
    return result;
}

/// Build T_n(k). The basis at input i is lexicographic on the k_i-subsets.
pub fn sector(comptime K: type, a: Allocator, v: Matrix(K), n: usize, degrees: []const usize) !Tensor(K) {
    if (n == 0 or v.cols == 0 or v.cols != degrees.len) return error.InvalidShape;
    const dims = try a.alloc(usize, v.cols);
    defer a.free(dims);
    var count: usize = 0;
    for (dims, degrees) |*d, k| {
        if (k > n) return error.InvalidDegree;
        d.* = try comb.binomial(n, k);
        count = try math.add(usize, count, k);
    }
    var out = try Tensor(K).init(a, dims);
    errdefer out.deinit();
    if (count != try math.mul(usize, v.rows, n)) return out;
    const buf = try a.alloc(usize, count);
    defer a.free(buf);
    const sets = try a.alloc([]const usize, v.cols);
    defer a.free(sets);
    const pos = try a.alloc(usize, v.cols);
    defer a.free(pos);
    for (out.data, 0..) |*x, index| {
        try layout.decode(dims, index, pos);
        var start: usize = 0;
        for (sets, pos, degrees) |*s, i, k| {
            const sub = buf[start..][0..k];
            try comb.subset(n, i, sub);
            s.* = sub;
            start += k;
        }
        x.* = try coefficient(K, a, v, n, sets);
    }
    return out;
}

pub fn splitSign(first: []const usize, second: []const usize) !i8 {
    if (first.len != second.len) return error.InvalidShape;
    var odd: u1 = 0;
    var prev: u1 = 0;
    for (first, second) |k, l| {
        odd ^= prev & @as(u1, @truncate(k));
        prev ^= @truncate(l);
    }
    return if (odd == 0) 1 else -1;
}

fn descending(weights: []const f64, i: usize, j: usize) bool {
    if (weights[i] == weights[j]) return i < j;
    return weights[i] > weights[j];
}
pub fn rankOf(comptime K: type, a: Allocator, v: Matrix(K), indices: []const usize) !usize {
    try layout.checkSet(v.cols, indices);
    var sub = try Matrix(K).init(a, v.rows, indices.len);
    defer sub.deinit();
    for (0..v.rows) |i| for (indices, 0..) |j, k| {
        sub.set(i, k, v.get(i, j));
    };
    return sub.rank(a);
}
/// Greedy maximum-weight basis (B.6). The input matrix must have full row rank.
/// Negative weights are retained when needed to reach rank r.
pub fn maxBasis(comptime K: type, a: Allocator, v: Matrix(K), weights: []const f64, out: []usize) !f64 {
    if (weights.len != v.cols or out.len != v.rows) return error.InvalidShape;
    const order = try a.alloc(usize, v.cols);
    defer a.free(order);
    for (order, weights, 0..) |*i, w, j| {
        i.* = j;
        _ = try finite(w);
    }
    std.mem.sort(usize, order, weights, descending);
    var n: usize = 0;
    var value: f64 = 0;
    for (order) |i| {
        if (n == v.rows) break;
        out[n] = i;
        if (try rankOf(K, a, v, out[0 .. n + 1]) == n) continue;
        value = try finite(value + weights[i]);
        n += 1;
    }
    if (n != v.rows) return error.NotSpanning;
    return value;
}

/// Explicit bases for repeated evaluation of small matroids. Unlike maxBasis
/// this pays a binomial enumeration cost up front. No field operations in samples.
pub const Bases = struct {
    allocator: Allocator,
    rank: usize,
    columns: usize,
    indices: []const usize,

    pub fn init(comptime K: type, a: Allocator, v: Matrix(K)) !Bases {
        if (v.cols == 0) return error.EmptySet;
        if (v.cols < v.rows) return error.NotSpanning;
        const cols = try a.alloc(usize, v.rows);
        defer a.free(cols);
        for (cols, 0..) |*c, i| c.* = i;
        var indices: std.ArrayList(usize) = .empty;
        errdefer indices.deinit(a);
        while (true) {
            if (try rankOf(K, a, v, cols) == v.rows) try indices.appendSlice(a, cols);
            if (!comb.nextSubset(v.cols, cols)) break;
        }
        if (v.rows != 0 and indices.items.len == 0) return error.NotSpanning;
        return .{ .allocator = a, .rank = v.rows, .columns = v.cols, .indices = try indices.toOwnedSlice(a) };
    }
    pub fn deinit(b: *Bases) void {
        b.allocator.free(b.indices);
        b.* = undefined;
    }
    pub fn count(b: Bases) usize {
        return if (b.rank == 0) 1 else b.indices.len / b.rank;
    }
    pub fn basis(b: Bases, i: usize) []const usize {
        return b.indices[i * b.rank ..][0..b.rank];
    }
    pub fn maximum(b: Bases, weights: []const f64) !f64 {
        if (weights.len != b.columns) return error.InvalidShape;
        for (weights) |w| _ = try finite(w);
        var best = -math.inf(f64);
        for (0..b.count()) |i| {
            var x: f64 = 0;
            for (b.basis(i)) |col| x += weights[col];
            best = @max(best, try finite(x));
        }
        return best;
    }
    /// Matroid rank of a subset = maximum number of its columns in a basis.
    pub fn rankOn(b: Bases, sites: []const usize) !usize {
        try layout.checkSet(b.columns, sites);
        var best: usize = 0;
        for (0..b.count()) |i| {
            var r: usize = 0;
            for (b.basis(i)) |col| r += @intFromBool(layout.contains(sites, col));
            best = @max(best, r);
        }
        return best;
    }
    /// Use the rank increments in place of the log projection sizes in (A.4).
    pub fn logProjection(b: Bases, _: Allocator, sites: []const usize) !f64 {
        return @floatFromInt(try b.rankOn(sites));
    }
    /// With all scores zero the support function is homogeneous, so the
    /// radial integral is determined by E(max(0,Z₁)) = ln 2 alone.
    pub fn unscoredPlane(b: Bases, a: Allocator, points: []const geo.Point) !f64 {
        if (points.len != b.columns) return error.InvalidShape;
        return math.ln2 * try gauss.planar(a, points, b, .greedy);
    }

    /// Exact piecewise-linear integration in dimension one. Each change of
    /// slope at z contributes its jump times log(1 + exp(-|z|)) above h(0).
    pub fn scoredLine(b: Bases, a: Allocator, xs: []const f64, scores: []const f64) !f64 {
        if (xs.len != b.columns or scores.len != b.columns) return error.InvalidShape;
        for (xs) |x| _ = try finite(x);
        const Line = struct {
            m: f64,
            t: f64,
            start: f64,
            fn less(_: void, x: @This(), y: @This()) bool {
                return x.m < y.m or (x.m == y.m and x.t > y.t);
            }
        };
        var total = try b.maximum(scores);
        const lines = try a.alloc(Line, b.count());
        defer a.free(lines);
        for (lines, 0..) |*l, i| {
            l.* = .{ .m = 0, .t = 0, .start = -math.inf(f64) };
            for (b.basis(i)) |j| {
                l.m += xs[j];
                l.t += scores[j];
            }
            _ = try finite(l.m);
            _ = try finite(l.t);
        }
        std.mem.sort(Line, lines, {}, Line.less);
        var n: usize = 0;
        for (lines) |line| {
            if (n > 0 and line.m == lines[n - 1].m) continue;
            var start: f64 = -math.inf(f64);
            while (n > 0) {
                const tail = lines[n - 1];
                start = try finite((tail.t - line.t) / (line.m - tail.m));
                if (n == 1 or start > tail.start) break;
                n -= 1;
            }
            lines[n] = line;
            lines[n].start = start;
            n += 1;
        }
        for (1..n) |i| total += (lines[i].m - lines[i - 1].m) * math.log1p(@exp(-@abs(lines[i].start)));
        return finite(total);
    }

    /// Gaussian scale mixture from p.101 with the omitted exponential tail
    /// replaced by its mean. Antithetic pairs use one common Z for all inputs.
    pub fn scored(b: Bases, comptime d: usize, a: Allocator, points: []const [d]f64, scores: []const f64, pairs: usize, terms: usize, seed: u64) !LogisticEstimate {
        if (points.len != b.columns or scores.len != b.columns) return error.InvalidShape;
        if (terms == 0 or pairs < 2) return error.InvalidParameter;
        const E = geo.Euclidean(d);
        try E.validate(points);
        var radius: f64 = 0;
        for (points, scores) |p, t| {
            _ = try finite(t);
            radius = @max(radius, try finite(E.dist(p, points[0])));
        }
        const w = try a.alloc(f64, b.columns);
        defer a.free(w);
        const factors = try a.alloc(f64, terms);
        defer a.free(factors);
        var tail: f64 = math.pi * math.pi / 6.0;
        for (factors, 1..) |*s, i| {
            const j: f64 = @floatFromInt(i);
            s.* = 1 / (j * j);
            tail -= s.*;
        }
        var rng = std.Random.DefaultPrng.init(seed);
        var stats = gauss.Moments{};
        for (0..pairs) |_| {
            var scale: f64 = @max(tail, 0);
            for (factors) |s| scale += s * rng.random().floatExp(f64);
            var z: E.V = undefined;
            for (&z) |*u| u.* = @sqrt(2 * scale) * rng.random().floatNorm(f64);
            var pair: f64 = 0;
            for ([_]f64{ 1, -1 }) |sign| {
                for (w, points, scores) |*v, p, t| v.* = t + sign * E.dot(E.sub(p, points[0]), z);
                pair += try b.maximum(w) / 2;
            }
            try stats.push(pair);
        }
        // For S = sum ξ_j/j², |√(2S) - √(2S')| ≤ |S-S'| / √(2ξ₁).
        // E ξ₁^(-1/2) = √π. Var(tail) ≤ 1/(3 terms³). The max-basis
        // support function has Lipschitz constant at most rank * radius.
        const m: f64 = @floatFromInt(terms);
        const bias = @as(f64, @floatFromInt(b.rank)) * radius * @sqrt(math.pi * @as(f64, @floatFromInt(d)) / (6 * m * m * m));
        return .{ .estimate = try stats.estimate(), .tail_bias_bound = try finite(bias) };
    }
};

pub const LogisticEstimate = struct {
    estimate: gauss.Estimate,
    /// Bound in real arithmetic independent of statistical standard error.
    tail_bias_bound: f64,
};
pub fn finiteGap(columns: usize, width: f64, n: usize) !f64 {
    if (n == 0 or columns == 0 or try finite(width) < 0) return error.InvalidParameter;
    return finite(@as(f64, @floatFromInt(columns)) * width * math.log1p(@as(f64, @floatFromInt(n))));
}
pub fn score(degrees: []const usize, scores: []const f64) !f64 {
    if (degrees.len != scores.len) return error.InvalidShape;
    var total: f64 = 0;
    for (degrees, scores) |k, t| total += @as(f64, @floatFromInt(k)) * t;
    return finite(total);
}
pub const TwoPoint = struct { limit: f64, maximum: f64, second_degree: usize };
/// Two nonzero columns of rank one (B.4), including the finite optimizer.
pub fn rankOnePair(distance: f64, t1: f64, t2: f64, n: usize) !TwoPoint {
    if (n == 0 or try finite(distance) < 0) return error.InvalidParameter;
    _ = try finite(t1);
    _ = try finite(t2);
    const limit = if (distance == 0) @max(t1, t2) else @max(t1, t2) + distance * math.log1p(@exp(-@abs(t1 - t2) / distance));
    var best = -math.inf(f64);
    var arg: usize = 0;
    var log_choose: f64 = 0;
    for (0..try math.add(usize, n, 1)) |k| {
        const s = distance * log_choose + @as(f64, @floatFromInt(k)) * t2 + @as(f64, @floatFromInt(n - k)) * t1;
        if (s > best) {
            best = s;
            arg = k;
        }
        if (k < n) log_choose += @log(@as(f64, @floatFromInt(n - k)) / @as(f64, @floatFromInt(k + 1)));
    }
    return .{ .limit = try finite(limit), .maximum = try finite(best), .second_degree = arg };
}

test "determinant sectors agree with direct determinant for every two-color subset" {
    const a = std.testing.allocator;
    var v = try Matrix(i64).fromSlice(a, 2, 4, &.{ 1, 0, 1, 1, 0, 1, 0, 1 });
    defer v.deinit();
    var big = try Matrix(i64).init(a, 4, 4);
    defer big.deinit();
    const choices = [_]([]const usize){ &.{}, &.{0}, &.{1}, &.{ 0, 1 } };
    for (0..256) |bits| {
        var sets: [4][]const usize = undefined;
        var used: usize = 0;
        @memset(big.data, 0);
        for (&sets, 0..) |*s, i| {
            s.* = choices[(bits >> (2 * @as(u6, @intCast(i)))) & 3];
            for (s.*) |color| {
                if (used < 4) for (0..2) |r| {
                    big.set(2 * color + r, used, v.get(r, i));
                };
                used += 1;
            }
        }
        const direct = if (used == 4) try big.determinant(a) else 0;
        try std.testing.expectEqual(direct, try coefficient(i64, a, v, 2, &sets));
    }
    var part = try sector(i64, a, v, 2, &.{ 1, 1, 1, 1 });
    defer part.deinit();
    try std.testing.expectEqual(4, part.supportSize());
    try std.testing.expectEqual(-1, try splitSign(&.{ 0, 1 }, &.{ 1, 0 }));
}

test "B.1 shared noise, exact line integral and B.2 finite gap" {
    const a = std.testing.allocator;
    var v = try Matrix(i64).fromSlice(a, 1, 2, &.{ 1, 1 });
    defer v.deinit();
    var b = try Bases.init(i64, a, v);
    defer b.deinit();
    const xs = &[_]geo.Point{ .{ 0, 0 }, .{ 0, 1 } };
    try std.testing.expectApproxEqAbs(@as(f64, math.ln2), try b.unscoredPlane(a, xs), 1e-14);
    try std.testing.expectApproxEqAbs(@as(f64, math.ln2), try b.scoredLine(a, &.{ 0, 1 }, &.{ 0, 0 }), 1e-14);
    const pair = try rankOnePair(1, 0, 0, 1);
    try std.testing.expectEqual(0.0, pair.maximum);
    try std.testing.expectEqual(@as(f64, math.ln2), pair.limit);
    const pair2 = try rankOnePair(3, -2, 1, 16);
    try std.testing.expectApproxEqAbs(pair2.limit, try b.scoredLine(a, &.{ 2, 5 }, &.{ -2, 1 }), 1e-13);
    const gap = 16 * pair2.limit - pair2.maximum;
    try std.testing.expect(gap >= 0 and gap <= try finiteGap(2, 3, 16));
    var tensor = try sector(i64, a, v, 4, &.{ 2, 2 });
    defer tensor.deinit();
    try std.testing.expectEqual(6, try tensor.cutRank(a, &.{0}));
    const sim = try b.scored(2, a, xs, &.{ 0, 0 }, 4096, 64, 777);
    try std.testing.expectApproxEqAbs(@as(f64, math.ln2), sim.estimate.value, 5 * sim.estimate.stderr + sim.tail_bias_bound);
}

test "B.6 exclude the dependent high-weight pair, including a negative second weight" {
    const a = std.testing.allocator;
    var v = try Matrix(i64).fromSlice(a, 2, 4, &.{ 1, 0, 1, 1, 0, 1, 0, 1 });
    defer v.deinit();
    var b = try Bases.init(i64, a, v);
    defer b.deinit();
    var cols: [2]usize = undefined;
    try std.testing.expectEqual(5, b.count());
    const w = &[_]f64{ 8, -1, 10, -3 };
    try std.testing.expectEqual(9.0, try maxBasis(i64, a, v, w, &cols));
    try std.testing.expectEqualSlices(usize, &.{ 2, 1 }, &cols);
    try std.testing.expectEqual(9.0, try b.maximum(w));
    try std.testing.expectEqual(9.0, try b.scoredLine(a, &.{ 0, 0, 0, 0 }, w));
    try std.testing.expectEqual(9.0, try score(&.{ 0, 1, 1, 0 }, w));
    try std.testing.expectEqual(1, try b.rankOn(&.{ 0, 2 }));
}

/// The attainable degree vectors, with repetitions of the same sum
/// removed after each new color. The rows are owned by the table.
pub const DegreeTable = struct {
    allocator: Allocator,
    rows: std.ArrayList([]const usize) = .empty,
    pub fn deinit(table: *DegreeTable) void {
        for (table.rows.items) |row| table.allocator.free(row);
        table.rows.deinit(table.allocator);
        table.* = undefined;
    }
    fn append(table: *DegreeTable, row: []const usize) ![]const usize {
        const owned = try table.allocator.dupe(usize, row);
        errdefer table.allocator.free(owned);
        try table.rows.append(table.allocator, owned);
        return owned;
    }
    /// Enumerate sums of n basis incidence vectors, including the
    /// unique empty sum when n=0. No determinant tensor is allocated.
    pub fn init(a: Allocator, b: Bases, n: usize) !DegreeTable {
        var table = DegreeTable{ .allocator = a };
        errdefer table.deinit();
        const row = try a.alloc(usize, b.columns);
        defer a.free(row);
        @memset(row, 0);
        _ = try table.append(row);
        for (0..n) |_| {
            var next = DegreeTable{ .allocator = a };
            errdefer next.deinit();
            var seen: std.StringHashMapUnmanaged(void) = .empty;
            defer seen.deinit(a);
            for (table.rows.items) |prev| {
                for (0..b.count()) |i| {
                    @memcpy(row, prev);
                    for (b.basis(i)) |j| row[j] += 1;
                    const key = std.mem.sliceAsBytes(row);
                    const entry = try seen.getOrPut(a, key);
                    if (!entry.found_existing) {
                        entry.key_ptr.* = std.mem.sliceAsBytes(try next.append(row));
                    }
                }
            }
            table.deinit();
            table = next;
        }
        return table;
    }
};

/// A complete spectral evaluation when inputs occupy two sites at
/// the supplied distance. Values in this module are in nats.
pub const CutPrice = struct {
    left: []const usize,
    distance: f64,
    pub fn price(self: CutPrice, comptime K: type, a: Allocator, t: Tensor(K), _: []const usize) !f64 {
        if (try finite(self.distance) < 0) return error.InvalidParameter;
        const r = try t.cutRank(a, self.left);
        if (r == 0) return error.ZeroSector;
        return finite(self.distance * @log(@as(f64, @floatFromInt(r))));
    }
};

pub const Maximum = struct {
    n: usize,
    columns: usize,
    sectors: usize,
    price: f64,
    degree_score: f64,
    value: f64,

    /// The interval for F in (B.2), conditional on using the spectral
    /// value of the given flat at all sectors and its correct width.
    pub fn limitInterval(self: Maximum, width: f64) !struct { lower: f64, upper: f64 } {
        const len: f64 = @floatFromInt(self.n);
        const gap = try finiteGap(self.columns, width, self.n);
        return .{ .lower = self.value / len, .upper = try finite(self.value / len + gap / len) };
    }
};

/// Compute M_n in (B.1) and write an attaining degree vector to 'out'.
/// The callback price(K,a,T,k) receives a borrowed nonzero sector and
/// its degrees, and returns the unscored value in natural logarithms.
/// At equal scores keep the first visited sector. Exhaustive for small n.
pub fn finiteMaximum(comptime K: type, a: Allocator, v: Matrix(K), n: usize, scores: []const f64, system: anytype, out: []usize) !Maximum {
    if (n == 0 or scores.len != v.cols or out.len != v.cols) return error.InvalidShape;
    for (scores) |x| _ = try finite(x);
    var b = try Bases.init(K, a, v);
    defer b.deinit();
    var table = try DegreeTable.init(a, b, n);
    defer table.deinit();
    var max: Maximum = undefined;
    var best: ?[]const usize = null;
    for (table.rows.items) |row| {
        var tensor = try sector(K, a, v, n, row);
        defer tensor.deinit();
        if (tensor.supportSize() == 0) return error.ZeroSector;
        const p = try finite(try system.price(K, a, tensor, row));
        const s = try score(row, scores);
        const value = try finite(p + s);
        if (best == null or value > max.value) {
            best = row;
            max = .{ .price = p, .degree_score = s, .value = value, .n = n, .columns = v.cols, .sectors = table.rows.items.len };
        }
    }
    @memcpy(out, best orelse return error.NotSpanning);
    return max;
}

test "B.1 finite maxima give the same optimum as the rank one formula" {
    const t = std.testing;
    const a = t.allocator;
    var v = try Matrix(i64).fromSlice(a, 1, 2, &.{ 1, -1 });
    defer v.deinit();
    var counts: [2]usize = undefined;
    const cut = CutPrice{ .left = &.{0}, .distance = 1.5 };
    for (1..6) |n| {
        const exact = try rankOnePair(cut.distance, 0.1, -0.2, n);
        const result = try finiteMaximum(i64, a, v, n, &.{ 0.1, -0.2 }, cut, &counts);
        try t.expectApproxEqAbs(exact.maximum, result.value, 1e-12);
        try t.expectEqual(exact.second_degree, counts[1]);
        try t.expectEqual(n + 1, result.sectors);
        const interval = try result.limitInterval(cut.distance);
        try t.expect(interval.lower <= exact.limit and exact.limit <= interval.upper);
    }
}
test "B.1 attainable degrees are exactly the nonzero shear sectors" {
    const t = std.testing;
    const a = t.allocator;
    const K = alg.PrimeField(3);
    const one = K.one;
    const zero = K.zero;
    var v = try Matrix(K).fromSlice(a, 2, 4, &.{ one, zero, one, one, zero, one, zero, one });
    defer v.deinit();
    var b = try Bases.init(K, a, v);
    defer b.deinit();
    var table = try DegreeTable.init(a, b, 2);
    defer table.deinit();
    var count: usize = 0;
    for (0..81) |i| {
        const k = [_]usize{ i % 3, i / 3 % 3, i / 9 % 3, i / 27 };
        var tensor = try sector(K, a, v, 2, &k);
        defer tensor.deinit();
        var found: usize = 0;
        for (table.rows.items) |row| if (std.mem.eql(usize, row, &k)) {
            found += 1;
        };
        try t.expectEqual(@as(usize, @intFromBool(tensor.supportSize() != 0)), found);
        count += found;
    }
    try t.expectEqual(count, table.rows.items.len);
    const cut = CutPrice{ .left = &.{ 0, 1 }, .distance = 1 };
    const scores = [_]f64{ 0.1, -0.4, 0.5, -0.7 };
    var out: [4]usize = undefined;
    const m1 = try finiteMaximum(K, a, v, 1, &scores, cut, &out);
    const m2 = try finiteMaximum(K, a, v, 2, &scores, cut, &out);
    const limit = try b.scoredLine(a, &.{ 0, 0, 1, 1 }, &scores);
    const window = try m2.limitInterval(1);
    try t.expect(m2.value >= 2 * m1.value - 1e-12);
    try t.expect(window.lower <= limit and limit <= window.upper);
}

/// Tensor of minors of A ⊗ I_n, grouped first by the row blocks of A
/// and then its column blocks. Within a block subsets are in increasing
/// lexicographic order. Unequal total degrees give the zero tensor.
/// This implements the [I | A] restriction of Appendix B, for rectangular
/// A as well as the shear. It does not materialize the Kronecker product.
pub fn minors(comptime K: type, a: Allocator, m: Matrix(K), n: usize, rows: []const usize, cols: []const usize) !Tensor(K) {
    const R = alg.Ops(K);
    if (n == 0 or rows.len != m.rows or cols.len != m.cols) return error.InvalidShape;
    const len = try math.add(usize, m.rows, m.cols);
    if (len == 0) return Tensor(K).fromSlice(a, &.{}, &.{R.one});
    const deg = try a.alloc(usize, len);
    defer a.free(deg);
    var k: usize = 0;
    var l: usize = 0;
    for (rows, 0..) |d, i| {
        if (d > n) return error.InvalidDegree;
        deg[i] = n - d;
        k = try math.add(usize, k, d);
    }
    for (cols, 0..) |d, i| {
        if (d > n) return error.InvalidDegree;
        deg[m.rows + i] = d;
        l = try math.add(usize, l, d);
    }
    var v = try Matrix(K).init(a, m.rows, len);
    defer v.deinit();
    for (0..m.rows) |i| {
        v.set(i, i, R.one);
        @memcpy(v.row(i)[m.rows..], m.row(i));
    }
    var det = try sector(K, a, v, n, deg);
    if (k != l) return det;
    defer det.deinit();
    var out = try Tensor(K).init(a, det.dims);
    errdefer out.deinit();
    const pos = try a.alloc(usize, len);
    defer a.free(pos);
    const colors = try a.alloc(usize, n);
    defer a.free(colors);
    // Transposing the ambient ordering from color-major to block-major
    // has C(n,2)*C(m.rows,2) inversions. The parity of C(n,2) is bit 1.
    const swap: u1 = @truncate((m.rows >> 1) & (n >> 1));
    for (out.data, 0..) |*entry, index| {
        try layout.decode(out.dims, index, pos);
        var odd = swap;
        var used: usize = 0;
        for (0..m.rows) |i| {
            // Complementation reverses lexicographic order.
            pos[i] = out.dims[i] - 1 - pos[i];
            try comb.subset(n, pos[i], colors[0..deg[i]]);
            for (colors[0..deg[i]]) |color| {
                // Laplace sign at the identity columns. Only parity enters.
                odd ^= @truncate(((i & n) ^ color) ^ used);
                used += 1;
            }
        }
        const x = try det.get(pos);
        entry.* = if (odd == 1) try R.neg(x) else x;
    }
    return out;
}

/// Expand T_n(V C) by the degrees of the intermediate columns of V.
/// This is the signed exterior substitution in B.3. The special choice
/// C = [I | c] adjoins a column in the span. For a local tensor restriction
/// the columns mixed by C must share their placement and score.
pub fn substitute(comptime K: type, a: Allocator, v: Matrix(K), change: Matrix(K), n: usize, degrees: []const usize) !Tensor(K) {
    const R = alg.Ops(K);
    if (v.cols != change.rows or degrees.len != change.cols or n == 0 or degrees.len == 0) return error.InvalidShape;
    const dims = try a.alloc(usize, degrees.len);
    defer a.free(dims);
    var total: usize = 0;
    for (degrees, dims) |k, *d| {
        if (k > n) return error.InvalidDegree;
        d.* = try comb.binomial(n, k);
        total = try math.add(usize, total, k);
    }
    var out = try Tensor(K).init(a, dims);
    errdefer out.deinit();
    if (total != try math.mul(usize, n, v.rows)) return out;
    var b = try Bases.init(K, a, v);
    defer b.deinit();
    var table = try DegreeTable.init(a, b, n);
    defer table.deinit();
    for (table.rows.items) |row| {
        var old = try sector(K, a, v, n, row);
        defer old.deinit();
        var maps = try minors(K, a, change, n, row, degrees);
        defer maps.deinit();
        for (old.data, 0..) |x, i| {
            if (R.eql(x, R.zero)) continue;
            for (out.data, maps.data[i * out.data.len ..][0..out.data.len]) |*y, z| y.* = try R.add(y.*, try R.mul(x, z));
        }
    }
    return out;
}

test "B.1 all shear minors in two colors agree with Laplace expansion" {
    const t = std.testing;
    const a = t.allocator;
    var m = try Matrix(i64).fromSlice(a, 2, 2, &.{ 1, 1, 0, 1 });
    defer m.deinit();
    var id = try Matrix(i64).identity(a, 2);
    defer id.deinit();
    var big = try m.kronecker(a, id);
    defer big.deinit();
    for (0..81) |u| {
        const k = [4]usize{ u % 3, u / 3 % 3, u / 9 % 3, u / 27 };
        var small = try minors(i64, a, m, 2, k[0..2], k[2..]);
        defer small.deinit();
        if (k[0] + k[1] != k[2] + k[3]) {
            try t.expectEqual(0, small.supportSize());
            continue;
        }
        for (small.data, 0..) |entry, i| {
            var pos: [4]usize = undefined;
            try layout.decode(small.dims, i, &pos);
            var picked: [2][4]usize = undefined;
            for (&picked, 0..) |*s, j| {
                const l = k[2 * j];
                const r = k[2 * j + 1];
                try comb.subset(2, pos[2 * j], s[0..l]);
                try comb.subset(2, pos[2 * j + 1], s[l .. l + r]);
                for (s[l .. l + r]) |*z| z.* += 2;
            }
            const r = k[0] + k[1];
            var block = try big.submatrix(a, picked[0][0..r], picked[1][0..r]);
            defer block.deinit();
            try t.expectEqual(try block.determinant(a), entry);
        }
    }
}
test "B.3 signed substitution agrees with adjoining the linear combination" {
    const t = std.testing;
    const a = t.allocator;
    var v = try Matrix(i64).fromSlice(a, 2, 3, &.{ 1, -1, 0, 1, 1, -2 });
    defer v.deinit();
    var change = try Matrix(i64).fromSlice(a, 3, 4, &.{ 1, 0, 0, 2, 0, 1, 0, -1, 0, 0, 1, 3 });
    defer change.deinit();
    var extended = try v.mul(a, change);
    defer extended.deinit();
    for ([_][4]usize{ .{ 1, 1, 1, 1 }, .{ 2, 0, 1, 1 }, .{ 1, 1, 0, 2 }, .{ 1, 2, 1, 0 } }) |k| {
        var x = try substitute(i64, a, v, change, 2, &k);
        defer x.deinit();
        var y = try sector(i64, a, extended, 2, &k);
        defer y.deinit();
        try t.expect(y.supportSize() != 0);
        try t.expectEqualSlices(i64, y.data, x.data);
    }
}
