//! Section 8. Full (R+1)-box of checks, with one lattice axis per
//! port and a dummy axis at zero. Physical sites may coincide. No
//! incidence table or enumeration of the lattice is needed for lookup.
const std = @import("std");
const shared = @import("shared.zig");
const math = std.math;
const Allocator = std.mem.Allocator;

pub const bucket = @import("tile_bucket.zig");

pub const Slot = union(enum) { tile: usize, outside: usize };
pub const Port = struct { label: usize, local: usize, site: usize, dim: usize };
pub const Shape = struct {
    /// Variables in (tile, copy, label) order. One value per shared label.
    inner: usize,
    /// All external legs in (port, exterior index, copy) order.
    outer: usize,
    /// Rows in (check, copy, label) order.
    syndrome: usize,
    /// Nonpivot external slots, preserving the original order.
    incoming: usize,
};

fn mul(x: usize, y: usize) !usize {
    return math.mul(usize, x, y);
}

fn overlap(xs: []const usize, ys: []const usize) bool {
    if (xs.len == 0 or ys.len == 0) return false;
    const x = @intFromPtr(xs.ptr);
    const y = @intFromPtr(ys.ptr);
    return if (x < y) (y - x) / @sizeOf(usize) < xs.len else (x - y) / @sizeOf(usize) < ys.len;
}

fn addMod(x: usize, y: usize, q: usize) usize {
    return if (x >= q - y) x - (q - y) else x + y;
}

fn subMod(x: usize, y: usize, q: usize) usize {
    return if (x >= y) x - y else q - (y - x);
}

/// Borrows the target. Unlike a packed tensor layout this incidence
/// model accepts repeated ports at the very same site. Empty products
/// and size-one alphabets have their usual mathematical meaning.
pub const Plan = struct {
    target: shared.Target,
    side: usize,
    copies: usize,
    ports: usize,
    axes: usize,
    tiles: usize,
    checks: usize,
    outside: usize,

    pub fn init(t: shared.Target, side: usize, copies: usize) !Plan {
        if (side == 0 or t.sites == 0) return error.EmptySet;
        var m: usize = 0;
        for (t.labels) |l| {
            if (l.sites.len == 0 or l.dim == 0) return error.InvalidDimension;
            for (l.sites) |x| if (x >= t.sites) return error.IndexOutOfRange;
            m = try math.add(usize, m, l.sites.len);
        }
        const d = try math.add(usize, m, 1);
        const plus = try math.add(usize, side, 1);
        const nc = try math.powi(usize, plus, d);
        const nt = try math.powi(usize, side, d);
        return .{ .target = t, .side = side, .copies = copies, .ports = m, .axes = d, .tiles = nt, .checks = nc, .outside = nc - nt };
    }

    pub fn shape(p: Plan) !Shape {
        const labels = try mul(p.target.labels.len, p.copies);
        const legs = try mul(p.outside, p.copies);
        return .{ .inner = try mul(p.tiles, labels), .outer = try mul(p.ports, legs), .syndrome = try mul(p.checks, labels), .incoming = try mul(p.ports - p.target.labels.len, legs) };
    }

    pub fn port(p: Plan, index: usize) !Port {
        var i = index;
        for (p.target.labels, 0..) |l, j| {
            if (i < l.sites.len) return .{ .label = j, .local = i, .site = l.sites[i], .dim = l.dim };
            i -= l.sites.len;
        }
        return error.IndexOutOfRange;
    }

    /// Scale n and volume R*n in the proof of VolumeBound.
    pub fn scale(p: Plan) !usize {
        return mul(p.tiles / p.side, p.copies);
    }
    pub fn volume(p: Plan) !usize {
        return mul(p.tiles, p.copies);
    }

    pub fn capacity(p: Plan) f64 {
        var bits: f64 = 0;
        for (p.target.labels) |l| bits += l.bits() * @as(f64, @floatFromInt(l.sites.len - 1));
        return bits * @as(f64, @floatFromInt(p.outside)) * @as(f64, @floatFromInt(p.copies));
    }

    /// Number of internal translated checks strictly below c. If c
    /// itself is internal its rank is exactly its tile number.
    fn rank(p: Plan, i: usize, c: usize) struct { before: usize, internal: bool } {
        if (c == p.checks) return .{ .before = p.tiles, .internal = false };
        var stride = p.checks;
        var block = p.tiles;
        var n: usize = 0;
        for (0..p.axes) |j| {
            stride /= p.side + 1;
            block /= p.side;
            const x = (c / stride) % (p.side + 1);
            const first = @intFromBool(i == j);
            if (x < first) return .{ .before = n, .internal = false };
            n += (x - first) * block;
            if (x - first == p.side) return .{ .before = n, .internal = false };
        }
        return .{ .before = n, .internal = true };
    }

    fn step(p: Plan, i: usize, t: usize) usize {
        var stride = p.tiles;
        var c: usize = 0;
        for (0..p.axes) |j| {
            stride /= p.side;
            c = c * (p.side + 1) + (t / stride) % p.side + @intFromBool(i == j);
        }
        return c;
    }

    /// Complete the translation t ↦ t + eᵢ by ordering unused checks
    /// lexicographically. The inverse is computed from a prefix count.
    pub fn plug(p: Plan, i: usize, slot: Slot) !usize {
        if (i >= p.ports) return error.IndexOutOfRange;
        switch (slot) {
            .tile => |t| {
                if (t >= p.tiles) return error.IndexOutOfRange;
                return p.step(i, t);
            },
            .outside => |d| {
                if (d >= p.outside) return error.IndexOutOfRange;
                var low: usize = 0;
                var high = p.checks;
                while (low < high) {
                    const mid = low + (high - low) / 2;
                    const count = mid + 1 - p.rank(i, mid + 1).before;
                    if (count <= d) low = mid + 1 else high = mid;
                }
                return low;
            },
        }
    }

    pub fn unplug(p: Plan, i: usize, c: usize) !Slot {
        if (i >= p.ports or c >= p.checks) return error.IndexOutOfRange;
        const r = p.rank(i, c);
        return if (r.internal) .{ .tile = r.before } else .{ .outside = c - r.before };
    }

    fn shapes(p: Plan, pivots: []const usize, x: []const usize, y: []const usize, rhs: []const usize, input: []const usize) !void {
        const sz = try p.shape();
        if (x.len != sz.inner or y.len != sz.outer or rhs.len != sz.syndrome or input.len != sz.incoming or pivots.len != p.target.labels.len) return error.InvalidShape;
        for (p.target.labels, pivots) |l, i| if (i >= l.sites.len) return error.IndexOutOfRange;
    }

    fn validateRows(p: Plan, rows: []const usize) !void {
        for (rows, 0..) |v, i| if (v >= p.target.labels[i % p.target.labels.len].dim) return error.InvalidSymbol;
    }

    fn row(p: Plan, t: usize, k: usize, j: usize) usize {
        return (t * p.copies + k) * p.target.labels.len + j;
    }

    fn leg(p: Plan, i: usize, d: usize, k: usize) usize {
        return (i * p.outside + d) * p.copies + k;
    }

    fn value(p: Plan, i: usize, c: usize, j: usize, k: usize, x: []const usize, y: []const usize) usize {
        const r = p.rank(i, c);
        return if (r.internal) x[p.row(r.before, k, j)] else y[p.leg(i, c - r.before, k)];
    }

    /// Map an arbitrary labeling to the syndrome and the nonpivot
    /// external labels. Each label uses its own cyclic group.
    pub fn record(p: Plan, pivots: []const usize, x: []const usize, y: []const usize, rhs: []usize, input: []usize) !void {
        try p.shapes(pivots, x, y, rhs, input);
        if (overlap(rhs, input) or overlap(x, rhs) or overlap(x, input) or overlap(y, rhs) or
            overlap(y, input) or overlap(pivots, input) or overlap(pivots, rhs)) return error.AliasedBuffer;
        try p.validateRows(x);
        if (rhs.len == 0) return;
        const stride = p.outside * p.copies;
        for (y, 0..) |v, idx| if (v >= (try p.port(idx / stride)).dim) return error.InvalidSymbol;
        var i: usize = 0;
        var next: usize = 0;
        @memset(rhs, 0);
        for (p.target.labels, pivots, 0..) |l, pivot, j| {
            for (0..l.sites.len) |u| {
                if (u != pivot) {
                    @memcpy(input[next..][0..stride], y[i * stride ..][0..stride]);
                    next += stride;
                }
                for (0..p.checks) |c| for (0..p.copies) |k| {
                    const r = p.row(c, k, j);
                    rhs[r] = addMod(rhs[r], p.value(i, c, j, k, x, y), l.dim);
                };
                i += 1;
            }
        }
    }

    fn solve(p: Plan, j: usize, first: usize, pivot: usize, c: usize, k: usize, rhs: []const usize, x: []const usize, y: []const usize) usize {
        const l = p.target.labels[j];
        var v = rhs[p.row(c, k, j)];
        for (0..l.sites.len) |u| {
            if (u == pivot) continue;
            v = subMod(v, p.value(first + u, c, j, k, x, y), l.dim);
        }
        return v;
    }

    /// Inverse of record for *any* right hand side and pivot list.
    /// Other internal labels at a pivot check have strictly larger
    /// pivot coordinate. Exterior pivot slots are solved last.
    pub fn decode(p: Plan, pivots: []const usize, rhs: []const usize, input: []const usize, x: []usize, y: []usize) !void {
        try p.shapes(pivots, x, y, rhs, input);
        if (overlap(x, y) or overlap(x, rhs) or overlap(x, input) or overlap(y, rhs) or
            overlap(y, input) or overlap(pivots, x) or overlap(pivots, y)) return error.AliasedBuffer;
        try p.validateRows(rhs);
        if (rhs.len == 0) return;
        const stride = p.outside * p.copies;
        var next: usize = 0;
        for (p.target.labels) |l| {
            const n = (l.sites.len - 1) * stride;
            for (input[next..][0..n]) |v| if (v >= l.dim) return error.InvalidSymbol;
            next += n;
        }
        next = 0;
        var first: usize = 0;
        for (p.target.labels, pivots, 0..) |l, pivot, j| {
            for (0..l.sites.len) |u| {
                if (u == pivot) continue;
                @memcpy(y[(first + u) * stride ..][0..stride], input[next..][0..stride]);
                next += stride;
            }
            const index = first + pivot;
            const block = try math.powi(usize, p.side, p.axes - index - 1);
            var h = p.side;
            while (h > 0) {
                h -= 1;
                var group: usize = 0;
                while (group < p.tiles) : (group += p.side * block) {
                    for (0..block) |z| {
                        const t = group + h * block + z;
                        const c = p.step(index, t);
                        for (0..p.copies) |k| {
                            x[p.row(t, k, j)] = p.solve(j, first, pivot, c, k, rhs, x, y);
                        }
                    }
                }
            }
            var d: usize = 0;
            for (0..p.checks) |c| {
                if (p.rank(index, c).internal) continue;
                for (0..p.copies) |k| {
                    y[p.leg(index, d, k)] = p.solve(j, first, pivot, c, k, rhs, x, y);
                }
                d += 1;
            }
            first += l.sites.len;
        }
    }
};

const expect = std.testing.expect;
const eq = std.testing.expectEqual;

test "every port completes the translated box with exactly D missing checks" {
    const t = shared.Target{ .sites = 2, .labels = &.{.{ .sites = &.{ 0, 1, 0 }, .dim = 4 }} };
    for (1..5) |r| {
        const p = try Plan.init(t, r, 2);
        try eq(try p.volume(), r * try p.scale());
        for (0..p.ports) |i| {
            var nt: usize = 0;
            var nd: usize = 0;
            for (0..p.checks) |c| {
                const v = try p.unplug(i, c);
                try eq(c, try p.plug(i, v));
                switch (v) {
                    .tile => |u| {
                        try eq(nt, u);
                        nt += 1;
                    },
                    .outside => |d| {
                        try eq(nd, d);
                        nd += 1;
                    },
                }
            }
            try eq(p.tiles, nt);
            try eq(p.outside, nd);
        }
    }
}

test "mixed moduli, maximum machine word, nonzero syndromes and arbitrary pivots" {
    const p = try Plan.init(.{ .sites = 2, .labels = &.{
        .{ .sites = &.{ 0, 1 }, .dim = 6 }, .{ .sites = &.{ 0, 0 }, .dim = math.maxInt(usize) }, .{ .sites = &.{1}, .dim = 1 },
    } }, 2, 3);
    const a = std.testing.allocator;
    const sz = try p.shape();
    const x = try a.alloc(usize, sz.inner);
    defer a.free(x);
    const y = try a.alloc(usize, sz.outer);
    defer a.free(y);
    const r = try a.alloc(usize, sz.syndrome);
    defer a.free(r);
    const v = try a.alloc(usize, sz.incoming);
    defer a.free(v);
    const x2 = try a.alloc(usize, sz.inner);
    defer a.free(x2);
    const y2 = try a.alloc(usize, sz.outer);
    defer a.free(y2);
    for (x, 0..) |*s, i| s.* = (math.maxInt(usize) - 1 - i) % p.target.labels[i % 3].dim;
    for (y, 0..) |*s, i| s.* = (math.maxInt(usize) - 1 - i) % (try p.port(i / (p.outside * 3))).dim;
    for (0..2) |u| for (0..2) |w| {
        const pivots = [3]usize{ u, w, 0 };
        try p.record(&pivots, x, y, r, v);
        try p.decode(&pivots, r, v, x2, y2);
        try std.testing.expectEqualSlices(usize, x, x2);
        try std.testing.expectEqualSlices(usize, y, y2);
    };
    r[2] = 1;
    try std.testing.expectError(error.InvalidSymbol, p.decode(&.{ 0, 1, 0 }, r, v, x2, y2));
    try std.testing.expectError(error.AliasedBuffer, p.decode(&.{ 0, 1, 0 }, r, v, r[0..sz.inner], y2));
}

test "all right hand sides and incoming bits for a one-tile binary wire" {
    const p = try Plan.init(.{ .sites = 1, .labels = &.{.{ .sites = &.{ 0, 0 }, .dim = 2 }} }, 1, 1);
    var rhs: [8]usize = undefined;
    var givens: [7]usize = undefined;
    var a: [8]usize = undefined;
    var b: [7]usize = undefined;
    var x: [1]usize = undefined;
    var y: [14]usize = undefined;
    for (0..32768) |z| {
        for (&rhs, 0..) |*v, i| v.* = (z >> @intCast(i)) & 1;
        for (&givens, 0..) |*v, i| v.* = (z >> @intCast(i + 8)) & 1;
        const pivots = [1]usize{z % 2};
        try p.decode(&pivots, &rhs, &givens, &x, &y);
        try p.record(&pivots, &x, &y, &a, &b);
        try eq(rhs, a);
        try eq(givens, b);
    }
}

test "implicit rank and select with a very large grid and a zero product" {
    const p = try Plan.init(.{ .sites = 2, .labels = &.{.{ .sites = &.{ 0, 1 }, .dim = 2 }} }, 10000, 1);
    const d = p.outside - 1;
    try eq(d, (try p.unplug(1, try p.plug(1, .{ .outside = d }))).outside);
    const z = try Plan.init(.{ .sites = 1, .labels = &.{} }, 11, 5);
    try z.record(&.{}, &.{}, &.{}, &.{}, &.{});
    try z.decode(&.{}, &.{}, &.{}, &.{}, &.{});
    try eq(0, z.capacity());
    try std.testing.expectError(error.Overflow, Plan.init(p.target, math.maxInt(usize), 1));
    try std.testing.expectError(error.IndexOutOfRange, p.plug(1, .{ .outside = d + 1 }));
}

const geo = @import("geometry.zig");
const grid = @import("gaussian_grid.zig");
const finite = @import("algebra.zig").Ops(f64).check;

/// Normalized coordinates, direction rule and integrated score for
/// the full check box. All functions work with repeated points.
pub fn Placement(comptime d: usize) type {
    const E = geo.Euclidean(d);
    const V = E.V;
    return struct {
        const Self = @This();
        plan: Plan,
        sites: []const V,

        pub fn init(p: Plan, xs: []const V) !Self {
            if (d == 0 or xs.len != p.target.sites) return error.InvalidShape;
            try E.validate(xs);
            return .{ .plan = p, .sites = xs };
        }

        fn point(self: Self, index: usize, base: usize, size: usize) !V {
            if (index >= size) return error.IndexOutOfRange;
            var stride = size;
            var z = E.origin;
            for (self.plan.target.labels) |l| for (l.sites) |site| {
                stride /= base;
                const scale = @as(f64, @floatFromInt(index / stride % base)) / @as(f64, @floatFromInt(self.plan.side));
                z = E.add(z, E.scale(self.sites[site], scale));
            };
            try E.validate(&.{z});
            return z;
        }
        pub fn center(self: Self, t: usize) !V {
            return self.point(t, self.plan.side, self.plan.tiles);
        }
        pub fn check(self: Self, c: usize) !V {
            return self.point(c, self.plan.side + 1, self.plan.checks);
        }
        pub fn exterior(self: Self, i: usize, u: usize) !V {
            return self.check(try self.plan.plug(i, .{ .outside = u }));
        }

        /// Any maximizer works, including on chamber walls.
        pub fn pivots(self: Self, g: V, out: []usize) !void {
            if (out.len != self.plan.target.labels.len) return error.InvalidShape;
            try E.validate(&.{g});
            for (self.plan.target.labels, out) |l, *i| {
                i.* = 0;
                var best: f64 = -math.inf(f64);
                for (l.sites, 0..) |s, u| {
                    const z = try finite(E.dot(g, self.sites[s]));
                    if (z > best) {
                        best = z;
                        i.* = u;
                    }
                }
            }
        }

        /// Sum of projected incoming positions times their bit weights.
        /// For one port the sum over missing positions is the sum of all
        /// checks minus that of all translated centers. This closed form
        /// also works for boxes too large to materialize.
        pub fn score(self: Self, g: V, pivot: []const usize) !f64 {
            const p = self.plan;
            if (pivot.len != p.target.labels.len) return error.InvalidShape;
            try E.validate(&.{g});
            var total: f64 = 0;
            for (p.target.labels) |l| for (l.sites) |s| {
                total = try finite(total + E.dot(self.sites[s], g));
            };
            const n: f64 = @floatFromInt(p.tiles / p.side);
            const offset = try finite(total * ((@as(f64, @floatFromInt(p.outside)) + n) / 2));
            var sum: f64 = 0;
            for (p.target.labels, pivot) |l, i| {
                if (i >= l.sites.len) return error.IndexOutOfRange;
                for (l.sites, 0..) |s, u| {
                    if (u != i) sum += l.bits() * (offset - n * E.dot(self.sites[s], g));
                }
            }
            return finite(sum * @as(f64, @floatFromInt(p.copies)));
        }

        /// Gaussian integral of the maximizing rule. The linear term
        /// vanishes by symmetry. Use the analytic formulas through 3D.
        pub fn integral(self: Self, a: Allocator) !f64 {
            if (d > 3) @compileError("use integralBounds above dimension three");
            var sum: f64 = 0;
            for (self.plan.target.labels) |l| {
                const points = try a.alloc(V, l.sites.len);
                defer a.free(points);
                for (points, l.sites) |*v, s| v.* = self.sites[s];
                const w = switch (d) {
                    1 => try E.diameter(points),
                    2 => try geo.delta(a, points),
                    3 => try @import("gaussian.zig").spatialWidth(a, points),
                    else => return error.InvalidShape,
                };
                sum += l.bits() * w;
            }
            return finite(sum * @as(f64, @floatFromInt(try self.plan.scale())));
        }

        pub fn integralBounds(self: Self, a: Allocator, opts: grid.Options) !grid.Bounds {
            var out = grid.Bounds{ .lower = 0, .upper = 0, .tail = 0, .evaluations = 0, .active_dimensions = 0 };
            for (self.plan.target.labels) |l| {
                const points = try a.alloc(V, l.sites.len);
                defer a.free(points);
                for (points, l.sites) |*v, s| v.* = self.sites[s];
                var left = opts;
                left.max_evaluations -= out.evaluations;
                const w = try grid.width(d, a, points, left);
                const factor = l.bits() * @as(f64, @floatFromInt(try self.plan.scale()));
                out.lower = try finite(out.lower + factor * w.lower);
                out.upper = try finite(out.upper + factor * w.upper);
                out.tail = try finite(out.tail + factor * w.tail);
                out.evaluations += w.evaluations;
                out.active_dimensions = @max(out.active_dimensions, w.active_dimensions);
            }
            return out;
        }
    };
}

test "physical displacement, closed flux formula and integrated price of repeated ports" {
    const p = try Plan.init(.{ .sites = 3, .labels = &.{
        .{ .sites = &.{ 0, 1, 2 }, .dim = 4 }, .{ .sites = &.{1}, .dim = 9 },
    } }, 2, 3);
    const xs = [_][2]f64{ .{ 1, -1 }, .{ 4, 3 }, .{ 4, 3 } };
    const v = try Placement(2).init(p, &xs);
    for (0..p.ports) |i| for (0..p.tiles) |t| {
        const c = try p.plug(i, .{ .tile = t });
        const z = geo.Plane.add(try v.center(t), geo.Plane.scale(xs[(try p.port(i)).site], 0.5));
        try eq(z, try v.check(c));
    };
    var chosen: [2]usize = undefined;
    for ([_][2]f64{ .{ 1, 0 }, .{ 0, 0 }, .{ -4, 3 }, .{ 1, -5 } }) |g| {
        try v.pivots(g, &chosen);
        var direct: f64 = 0;
        for (0..p.ports) |i| {
            const port = try p.port(i);
            if (chosen[port.label] == port.local) continue;
            for (0..p.outside) |u| direct += 3 * p.target.labels[port.label].bits() * geo.Plane.dot(try v.exterior(i, u), g);
        }
        try std.testing.expectApproxEqAbs(direct, try v.score(g, &chosen), 1e-8);
    }
    const a = std.testing.allocator;
    try eq(@as(f64, 480), try v.integral(a));
    const bound = try v.integralBounds(a, .{});
    try expect(bound.lower <= 480 and 480 <= bound.upper);
}
