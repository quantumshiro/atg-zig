//! §§3, 6. Finite tables δ(P) = H(D_P(2)), indexed by subsets of terminals.
//! The full table has 2^n entries. Necessary inequalities do not establish
//! the existence of a spectral point extending arbitrary supplied data.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const geo = @import("geometry.zig");
const layout = @import("layout.zig");
const shared = @import("shared.zig");
const bounds = @import("bounds.zig");
const Tensor = @import("tensor.zig").Tensor;
const finite = @import("algebra.zig").Ops(f64).check;

fn length(n: usize) !usize {
    if (n < 2 or n >= @bitSizeOf(usize)) return error.InvalidDimension;
    return @as(usize, 1) << @intCast(n);
}

fn subsetMask(sites: []const usize) usize {
    var m: usize = 0;
    for (sites) |i| m |= @as(usize, 1) << @intCast(i);
    return m;
}
fn scalar(n: usize) f64 {
    return @floatFromInt(n);
}

pub const Profile = struct {
    allocator: Allocator,
    n: usize,
    delta: []f64,

    pub fn deinit(self: *Profile) void {
        self.allocator.free(self.delta);
        self.* = undefined;
    }
    pub fn scale(self: Profile) f64 {
        return self.delta[self.delta.len - 1];
    }

    /// One normalized flattening rank. δ is the cut pseudometric on pairs.
    pub fn cut(a: Allocator, n: usize, left: []const usize) !Profile {
        const len = try length(n);
        try layout.checkSet(n, left);
        if (left.len == 0 or left.len == n) return error.TrivialCut;
        const m = subsetMask(left);
        const d = try a.alloc(f64, len);
        for (d, 0..) |*x, i| x.* = if (i & m != 0 and i & ~m != 0) 1 else 0;
        return .{ .allocator = a, .n = n, .delta = d };
    }
    pub fn planar(a: Allocator, points: []const geo.Point) !Profile {
        const len = try length(points.len);
        const d = try a.alloc(f64, len);
        errdefer a.free(d);
        var set: [@bitSizeOf(usize)]geo.Point = undefined;
        for (d, 0..) |*x, i| {
            var bits = i;
            var k: usize = 0;
            while (bits != 0) : (bits &= bits - 1) {
                set[k] = points[@ctz(bits)];
                k += 1;
            }
            x.* = if (k < 2) 0 else try geo.delta(a, set[0..k]);
        }
        return .{ .allocator = a, .n = points.len, .delta = d };
    }
    pub fn fromSlice(a: Allocator, n: usize, d: []const f64, tol: f64) !Profile {
        if (d.len != try length(n)) return error.InvalidShape;
        var p = Profile{ .allocator = a, .n = n, .delta = try a.dupe(f64, d) };
        errdefer p.deinit();
        try p.validate(tol);
        return p;
    }

    /// Test normalization, monotonicity and tree upper bounds by adjoining
    /// one terminal at a time. Includes every triangle inequality.
    pub fn validate(self: Profile, tol: f64) !void {
        if (self.delta.len != try length(self.n)) return error.InvalidShape;
        if (tol < 0 or !math.isFinite(tol)) return error.InvalidParameter;
        for (self.delta, 0..) |x, i| {
            if (!math.isFinite(x) or x < 0) return error.InvalidValue;
            if (@popCount(i) < 2) {
                if (x != 0) return error.InvalidValue;
                continue;
            }
            var bits = i;
            while (bits != 0) : (bits &= bits - 1) {
                const bit = bits & (0 -% bits);
                const rest = i ^ bit;
                const y = self.delta[rest];
                if (y > x + tol) return error.NotMonotone;
                var js = rest;
                while (js != 0) : (js &= js - 1) {
                    const pair = bit | (js & (0 -% js));
                    if (x > y + self.delta[pair] + tol) return error.TreeBound;
                }
            }
        }
    }

    pub fn value(self: Profile, t: shared.Target) !f64 {
        if (self.n != t.sites) return error.InvalidShape;
        try t.validate();
        var v: f64 = 0;
        for (t.labels) |l| v += l.bits() * self.delta[subsetMask(l.sites)];
        return finite(v);
    }

    pub const Distortion = struct { factor: f64, maximizer: usize };

    /// t_f relative to a table of geometric widths. Divides the functional
    /// by its full scale so an arbitrary positive normalization is allowed.
    pub fn distortion(self: Profile, flat: Profile) !Distortion {
        if (self.n != flat.n) return error.InvalidShape;
        if (!(self.scale() > 0)) return error.InvalidScale;
        var best: Distortion = .{ .factor = 0, .maximizer = 0 };
        for (self.delta, flat.delta, 0..) |v, w, i| {
            if (@popCount(i) < 2) continue;
            if (!(w > 0)) return error.CoincidentPoints;
            const ratio = try finite(v / self.scale() / w);
            if (ratio > best.factor) best = .{ .factor = ratio, .maximizer = i };
        }
        return best;
    }

    /// Bits on each P of the common comparison tensor X. For the
    /// normalized functional of any cut, log₂ f(X) ≥ budget * t_f.
    pub fn probe(self: Profile, a: Allocator, budget: f64) ![]usize {
        if (budget < 0 or !math.isFinite(budget)) return error.InvalidParameter;
        const bits = try a.alloc(usize, self.delta.len);
        errdefer a.free(bits);
        for (bits, self.delta, 0..) |*b, d, i| {
            if (@popCount(i) < 2) {
                b.* = 0;
                continue;
            }
            if (!(d > 0)) return error.CoincidentPoints;
            const v = @ceil(budget / d);
            if (v >= @exp2(@as(f64, @floatFromInt(@bitSizeOf(usize))))) return error.Overflow;
            b.* = @intFromFloat(v);
        }
        return bits;
    }

    pub fn probeValue(self: Profile, bits: []const usize, selector: usize) !f64 {
        if (self.delta.len != bits.len) return error.InvalidShape;
        var total = bounds.zero_value;
        for (bits, self.delta, 0..) |k, x, i| {
            if (@popCount(i) < 2) continue;
            total = try bounds.directSum(self.scale(), &.{ total, scalar(k) * x });
        }
        return finite(total + scalar(selector) * self.scale());
    }

    /// Dense materialization of the direct sum X for small dimensions.
    pub fn denseProbe(self: Profile, comptime K: type, a: Allocator, bits: []const usize) !Tensor(K) {
        if (bits.len != self.delta.len) return error.InvalidShape;
        var tensor: ?Tensor(K) = null;
        errdefer if (tensor) |*t| t.deinit();
        var sites: [@bitSizeOf(usize)]usize = undefined;
        for (bits, 0..) |k, i| {
            if (@popCount(i) < 2) continue;
            if (k >= @bitSizeOf(usize)) return error.Overflow;
            var m = i;
            var j: usize = 0;
            while (m != 0) : (m &= m - 1) {
                sites[j] = @ctz(m);
                j += 1;
            }
            const term = shared.Target{ .sites = self.n, .labels = &.{.{ .sites = sites[0..j], .dim = @as(usize, 1) << @intCast(k) }} };
            var next = try term.dense(K, a);
            if (tensor) |*old| {
                defer next.deinit();
                const sum = try old.directSum(a, next);
                old.deinit();
                tensor = sum;
            } else tensor = next;
        }
        return tensor orelse error.EmptySet;
    }
};

test "probe on three terminals dominates every normalized cut" {
    const t = std.testing;
    const a = t.allocator;
    var flat = try Profile.planar(a, &.{ .{ 0, 0 }, .{ 1, 0 }, .{ 3, 0 } });
    defer flat.deinit();
    try flat.validate(1e-12);
    const bits = try flat.probe(a, 1.5);
    defer a.free(bits);
    var x = try flat.denseProbe(i64, a, bits);
    defer x.deinit();
    for (0..3) |i| {
        var f = try Profile.cut(a, 3, &.{i});
        defer f.deinit();
        try f.validate(0);
        const d = try f.distortion(flat);
        const v = try f.probeValue(bits, 0);
        try t.expect(v >= 1.5 * d.factor);
        try t.expectApproxEqAbs(@log2(scalar(try x.cutRank(a, &.{i}))), v, 1e-12);
    }
    try t.expect(try flat.probeValue(bits, 2) <= 1.5 + 3 + 3 * 2 + 3 * 2);
    const target = shared.Target{ .sites = 3, .labels = &.{.{ .sites = &.{ 1, 2 }, .dim = 4 }} };
    try t.expectEqual(4, try flat.value(target));
    try t.expectError(error.TreeBound, Profile.fromSlice(a, 3, &.{ 0, 0, 0, 1, 0, 1, 1, 3 }, 0));
}
