//! The signed-permutation average of §8.3. Each label has one common
//! permutation and independent signs on the first k−1 incidences. The last
//! incidence carries their pointwise product.
const std = @import("std");
const math = std.math;
const alg = @import("algebra.zig");
const Tensor = @import("tensor.zig").Tensor;
const layout = @import("layout.zig");
const Target = @import("shared.zig").Target;
const Allocator = std.mem.Allocator;

pub fn projection(comptime K: type, a: Allocator, target: Target, x: Tensor(K)) !Tensor(K) {
    var y = try target.dense(K, a);
    defer y.deinit();
    const R = alg.Ops(K);
    return y.scale(a, try R.div(try y.inner(x), try R.fromInt(try target.supportSize())));
}
pub fn cardinality(t: Target) !usize {
    try t.validate();
    var n: usize = 1;
    for (t.labels) |label| {
        const signs = try math.mul(usize, label.dim, label.sites.len - 1);
        if (signs >= @bitSizeOf(usize)) return error.Overflow;
        n = try math.mul(usize, n, @as(usize, 1) << @intCast(signs));
        var i: usize = 2;
        while (i <= label.dim) : (i += 1) n = try math.mul(usize, n, i);
    }
    return n;
}

pub const Action = struct {
    allocator: Allocator,
    target: Target,
    permutations: []usize,
    signs: []bool,
    pub fn deinit(s: *Action) void {
        s.allocator.free(s.permutations);
        s.allocator.free(s.signs);
        s.* = undefined;
    }
    fn init(a: Allocator, t: Target) !Action {
        try t.validate();
        var np: usize = 0;
        var ns: usize = 0;
        for (t.labels) |label| {
            np = try math.add(usize, np, label.dim);
            ns = try math.add(usize, ns, try math.mul(usize, label.dim, label.sites.len - 1));
        }
        const perm = try a.alloc(usize, np);
        errdefer a.free(perm);
        return .{ .allocator = a, .target = t, .permutations = perm, .signs = try a.alloc(bool, ns) };
    }
    /// Enumeration in mixed factorial and binary radices.
    pub fn nth(a: Allocator, t: Target, index: usize) !Action {
        if (index >= try cardinality(t)) return error.InvalidIndex;
        const action = try init(a, t);
        var k = index;
        for (action.signs) |*bit| {
            bit.* = k & 1 != 0;
            k >>= 1;
        }
        var start: usize = 0;
        for (t.labels) |label| {
            const perm = action.permutations[start..][0..label.dim];
            for (perm, 0..) |*v, i| {
                v.* = i;
                std.mem.swap(usize, v, &perm[k % (i + 1)]);
                k /= i + 1;
            }
            start += label.dim;
        }
        return action;
    }
    pub fn sample(a: Allocator, t: Target, rng: std.Random) !Action {
        const action = try init(a, t);
        for (action.signs) |*bit| bit.* = rng.boolean();
        var start: usize = 0;
        for (t.labels) |label| {
            const perm = action.permutations[start..][0..label.dim];
            for (perm, 0..) |*v, i| v.* = i;
            rng.shuffle(usize, perm);
            start += label.dim;
        }
        return action;
    }
    pub fn apply(s: Action, comptime K: type, a: Allocator, x: Tensor(K)) !Tensor(K) {
        const dims = try s.target.dimensions(a);
        defer a.free(dims);
        if (!std.mem.eql(usize, dims, x.dims)) return error.InvalidShape;
        const src = try a.alloc(usize, dims.len);
        defer a.free(src);
        const dst = try a.alloc(usize, dims.len);
        defer a.free(dst);
        const stride = try a.alloc(usize, dims.len);
        defer a.free(stride);
        var out = try Tensor(K).init(a, dims);
        errdefer out.deinit();
        for (x.data, 0..) |v, i| {
            try layout.decode(dims, i, src);
            @memset(dst, 0);
            @memset(stride, 1);
            var ps = s.permutations.len;
            var ss = s.signs.len;
            var l = s.target.labels.len;
            var minus = false;
            while (l > 0) {
                l -= 1;
                const label = s.target.labels[l];
                const d = label.dim;
                const k = label.sites.len;
                ps -= d;
                ss -= (k - 1) * d;
                const last = src[label.sites[k - 1]] % d;
                for (label.sites, 0..) |site, j| {
                    const value = src[site] % d;
                    src[site] /= d;
                    if (j != k - 1) {
                        const row = ss + j * d;
                        minus = minus != (s.signs[row + value] != s.signs[row + last]);
                    }
                    dst[site] += s.permutations[ps + value] * stride[site];
                    stride[site] *= d;
                }
            }
            try out.set(dst, if (minus) try alg.Ops(K).neg(v) else v);
        }
        return out;
    }
};

/// Exact uniform average when K is a characteristic-zero exact field.
/// Cost is proportional to cardinality(t), including sign choices.
pub fn average(comptime K: type, a: Allocator, t: Target, x: Tensor(K)) !Tensor(K) {
    const n = try cardinality(t);
    const R = alg.Ops(K);
    var out = try Tensor(K).init(a, x.dims);
    errdefer out.deinit();
    for (0..n) |i| {
        var action = try Action.nth(a, t, i);
        defer action.deinit();
        var y = try action.apply(K, a, x);
        defer y.deinit();
        for (y.data, out.data) |u, *v| v.* = try R.add(v.*, u);
    }
    const scale = try R.fromInt(n);
    for (out.data) |*v| v.* = try R.div(v.*, scale);
    return out;
}

pub fn sampleCount(epsilon: f64, gamma: f64, power: usize) !usize {
    if (!(epsilon > 0 and epsilon <= 1 and gamma > 0 and gamma <= 1)) return error.InvalidParameter;
    const result = @ceil(@exp2(-2 * (@log2(epsilon) + @as(f64, @floatFromInt(power)) * @log2(gamma))));
    if (result >= @exp2(@as(f64, @floatFromInt(@bitSizeOf(usize))))) return error.Overflow;
    return @intFromFloat(result);
}
/// Log₂ of the root mean square bound for the discarded low tail (§8.2).
pub fn rmsTailLog(capacity: f64, tiles: usize, epsilon: f64, cutoff: f64) !f64 {
    if (!math.isFinite(capacity) or capacity < 0 or tiles == 0 or !(epsilon >= 0 and epsilon < 1.0 / 3.0 and cutoff >= 0 and cutoff <= 1)) return error.InvalidParameter;
    if (epsilon == 0 or cutoff == 1) return -math.inf(f64);
    return capacity / 2 + @as(f64, @floatFromInt(tiles)) * (math.log1p(3 * epsilon) / math.ln2 - cutoff);
}

test "exhaustive signed-permutation average equals rational projection" {
    const a = std.testing.allocator;
    const Q = alg.Rational;
    const t = Target{ .sites = 3, .labels = &.{ .{ .sites = &.{ 0, 1, 2 }, .dim = 2 }, .{ .sites = &.{ 1, 2 }, .dim = 2 } } };
    try std.testing.expectEqual(256, try cardinality(t));
    var x = try Tensor(Q).init(a, &.{ 2, 4, 4 });
    defer x.deinit();
    for (x.data, 0..) |*v, i| v.* = Q.int(@as(i128, @intCast(i)) - 5);
    var avg = try average(Q, a, t, x);
    defer avg.deinit();
    var exact = try projection(Q, a, t, x);
    defer exact.deinit();
    try std.testing.expect(avg.eql(exact));
    try std.testing.expectEqual(4, avg.supportSize());
    var rng = std.Random.DefaultPrng.init(123);
    var g = try Action.sample(a, t, rng.random());
    defer g.deinit();
    var y = try g.apply(Q, a, exact);
    defer y.deinit();
    try std.testing.expect(y.eql(exact));
    try std.testing.expectEqual(64, try sampleCount(0.5, 0.5, 2));
    try std.testing.expect(try rmsTailLog(100, 2000, 0.01, 0.1) < 0);
}
