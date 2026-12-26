//! The lattice construction of §8.2. A variable represents one shared tile
//! label or one free boundary port. A check is a sum in Z/qZ, including when
//! q is composite. Lattice points are kept distinct after physical projection.
const std = @import("std");
const shared = @import("shared.zig");
const geo = @import("geometry.zig");
const layout = @import("layout.zig");
const gauss = @import("gaussian.zig");
const alg = @import("algebra.zig");
const Tensor = @import("tensor.zig").Tensor;
const math = std.math;
const Allocator = std.mem.Allocator;
const Point = geo.Point;

const Check = struct { label: usize, start: usize };
pub const Leg = struct { site: usize, label: usize, dim: usize, position: Point };
pub const Box = struct {
    allocator: Allocator,
    target: shared.Target,
    points: []const Point,
    side: usize,
    tiles: usize,
    checks: []const Check,
    variables: []const usize,
    legs: []const Leg,

    pub fn deinit(b: *Box) void {
        b.allocator.free(b.checks);
        b.allocator.free(b.variables);
        b.allocator.free(b.legs);
        b.* = undefined;
    }
    /// Borrows target and points. Tile indices start at zero (a common translation).
    pub fn init(a: Allocator, t: shared.Target, points: []const Point, side: usize) !Box {
        try t.validate();
        try geo.Plane.validate(points);
        if (side == 0 or t.sites != points.len) return error.InvalidShape;
        if (t.labels.len == 0) return error.EmptySet;
        for (points, 0..) |x, i| for (points[0..i]) |y| {
            if (std.mem.eql(f64, &x, &y)) return error.DuplicatePoint;
        };
        const tiles = try math.powi(usize, side, t.sites);
        const inner = try math.mul(usize, tiles, t.labels.len);
        const dims = try a.alloc(usize, t.sites);
        defer a.free(dims);
        @memset(dims, side);
        const y = try a.alloc(usize, t.sites);
        defer a.free(y);
        var checks: std.ArrayList(Check) = .empty;
        defer checks.deinit(a);
        var vars: std.ArrayList(usize) = .empty;
        defer vars.deinit(a);
        var legs: std.ArrayList(Leg) = .empty;
        defer legs.deinit(a);
        for (0..tiles) |o| {
            try layout.decode(dims, o, y);
            var center = geo.Plane.origin;
            for (y, points) |u, p| center = geo.Plane.add(center, geo.Plane.scale(p, @floatFromInt(u)));
            for (t.labels, 0..) |label, nu| {
                ports: for (label.sites, 0..) |s, i| {
                    y[s] += 1;
                    defer y[s] -= 1;
                    // Visit y only from the earliest incident port.
                    if (y[s] < side) for (label.sites[0..i]) |prev| {
                        if (y[prev] > 0) continue :ports;
                    };
                    const point = geo.Plane.scale(geo.Plane.add(center, points[s]), 1 / @as(f64, @floatFromInt(side)));
                    try geo.Plane.validate(&.{point});
                    try checks.append(a, .{ .label = nu, .start = vars.items.len });
                    for (label.sites) |j| {
                        if (y[j] > 0 and (j == s or y[s] < side)) {
                            y[j] -= 1;
                            const tile = try layout.encode(dims, y);
                            y[j] += 1;
                            try vars.append(a, tile * t.labels.len + nu);
                        } else {
                            try vars.append(a, try math.add(usize, inner, legs.items.len));
                            try legs.append(a, .{ .site = j, .label = nu, .dim = label.dim, .position = point });
                        }
                    }
                }
            }
        }
        const cs = try checks.toOwnedSlice(a);
        errdefer a.free(cs);
        const vs = try vars.toOwnedSlice(a);
        errdefer a.free(vs);
        return .{ .allocator = a, .target = t, .points = points, .side = side, .tiles = tiles, .checks = cs, .variables = vs, .legs = try legs.toOwnedSlice(a) };
    }

    fn innerCount(b: Box) usize {
        return b.tiles * b.target.labels.len;
    }
    fn maxSite(b: Box, label: usize, g: Point) !usize {
        const sites = b.target.labels[label].sites;
        var best = sites[0];
        var tied = false;
        var projected = try alg.Ops(f64).check(geo.Plane.dot(b.points[best], g));
        for (sites[1..]) |s| {
            const x = try alg.Ops(f64).check(geo.Plane.dot(b.points[s], g));
            if (x == projected) tied = true;
            if (x > projected) {
                best = s;
                projected = x;
                tied = false;
            }
        }
        if (tied) return error.OnChamberWall;
        return best;
    }

    pub fn incoming(b: Box, a: Allocator, g: Point) ![]usize {
        var out: std.ArrayList(usize) = .empty;
        errdefer out.deinit(a);
        for (b.legs, 0..) |leg, i| {
            if (try b.maxSite(leg.label, g) != leg.site) try out.append(a, i);
        }
        return out.toOwnedSlice(a);
    }
    pub fn capacity(b: Box) f64 {
        var bits: f64 = 0;
        for (b.target.labels, 0..) |l, i| {
            var n: usize = 0;
            for (b.checks) |check| n += @intFromBool(check.label == i);
            bits += @as(f64, @floatFromInt((l.sites.len - 1) * (n - b.tiles))) * l.bits();
        }
        return bits;
    }

    /// Solve the oriented checks in topological order. Values use incoming()
    /// order. Returns all boundary values in legs order, owned by the caller.
    pub fn complete(b: Box, a: Allocator, g: Point, values: []const usize) ![]usize {
        const incoming_ids = try b.incoming(a, g);
        defer a.free(incoming_ids);
        if (values.len != incoming_ids.len) return error.InvalidShape;
        const n = b.innerCount();
        const unset = math.maxInt(usize);
        const all = try a.alloc(usize, try math.add(usize, n, b.legs.len));
        defer a.free(all);
        @memset(all, unset);
        for (incoming_ids, values) |id, v| {
            if (v >= b.legs[id].dim) return error.InvalidIndex;
            all[n + id] = v;
        }
        var todo = b.checks.len;
        while (todo > 0) {
            const before = todo;
            next: for (b.checks) |check| {
                const l = b.target.labels[check.label];
                const s = try b.maxSite(check.label, g);
                const ids = b.variables[check.start..][0..l.sites.len];
                const output = ids[std.mem.indexOfScalar(usize, l.sites, s).?];
                if (all[output] != unset) continue;
                var sum: usize = 0;
                for (ids) |id| {
                    if (id == output) continue;
                    if (all[id] == unset) continue :next;
                    sum = @intCast((@as(u128, sum) + all[id]) % l.dim);
                }
                all[output] = if (sum == 0) 0 else l.dim - sum;
                todo -= 1;
            }
            if (todo == before) return error.CyclicDependency;
        }
        return a.dupe(usize, all[n..]);
    }

    pub fn flux(b: Box, a: Allocator) !f64 {
        const sectors = try gauss.projectionChambers(a, b.points);
        defer a.free(sectors);
        var sum: f64 = 0;
        for (sectors) |sector| {
            const ids = try b.incoming(a, sector.direction);
            defer a.free(ids);
            for (ids) |id| {
                const leg = b.legs[id];
                sum += geo.Plane.dot(sector.integral(), leg.position) * b.target.labels[leg.label].bits();
            }
        }
        return alg.Ops(f64).check(sum);
    }
    pub fn boundary(b: Box, a: Allocator, g: Point) !Tensor(i64) {
        const incoming_ids = try b.incoming(a, g);
        defer a.free(incoming_ids);
        const input_dims = try a.alloc(usize, incoming_ids.len);
        defer a.free(input_dims);
        for (incoming_ids, input_dims) |id, *d| d.* = b.legs[id].dim;
        const dims = try a.alloc(usize, b.legs.len);
        defer a.free(dims);
        for (b.legs, dims) |l, *d| d.* = l.dim;
        const input = try a.alloc(usize, input_dims.len);
        defer a.free(input);
        var out = try Tensor(i64).init(a, dims);
        errdefer out.deinit();
        for (0..try layout.size(input_dims)) |i| {
            try layout.decode(input_dims, i, input);
            const word = try b.complete(a, g, input);
            defer a.free(word);
            if (try out.get(word) != 0) return error.NotBijective;
            try out.set(word, 1);
        }
        return out;
    }
};

test "parity sweeps from different chambers recover one boundary tensor" {
    const a = std.testing.allocator;
    const target = shared.Target{ .sites = 2, .labels = &.{.{ .sites = &.{ 0, 1 }, .dim = 3 }} };
    const points = &[_]Point{ .{ 0, 0 }, .{ 3, 4 } };
    var b = try Box.init(a, target, points, 2);
    defer b.deinit();
    var x = try b.boundary(a, .{ 1, 0 });
    defer x.deinit();
    var y = try b.boundary(a, .{ -1, 0 });
    defer y.deinit();
    try std.testing.expect(x.eql(y));
    try std.testing.expectEqual(27, x.supportSize());
    try std.testing.expectApproxEqAbs(@log2(@as(f64, 27)), b.capacity(), 1e-14);
    try std.testing.expectApproxEqAbs(10 * @log2(@as(f64, 3)), try b.flux(a), 1e-12);
    try std.testing.expectError(error.OnChamberWall, b.incoming(a, .{ 0, 0 }));
}
test "8.2 unrounded flux with overlapping labels on a non-integral placement" {
    const a = std.testing.allocator;
    const target = shared.Target{ .sites = 3, .labels = &.{ .{ .sites = &.{ 0, 1, 2 }, .dim = 2 }, .{ .sites = &.{ 1, 2 }, .dim = 3 } } };
    const points = &[_]Point{ .{ 0, 0 }, .{ 1, 0 }, .{ 0.5, @sqrt(3.0) / 2.0 } };
    const p = try target.prices(a, points);
    for (1..5) |r| {
        var b = try Box.init(a, target, points, r);
        defer b.deinit();
        try std.testing.expectApproxEqAbs(@as(f64, @floatFromInt(r * r)) * p.weight, try b.flux(a), 1e-10);
        const incoming_ids = try b.incoming(a, .{ 1, 2 });
        defer a.free(incoming_ids);
        const input = try a.alloc(usize, incoming_ids.len);
        defer a.free(input);
        @memset(input, 1);
        const result = try b.complete(a, .{ 1, 2 }, input);
        defer a.free(result);
        for (incoming_ids) |id| try std.testing.expectEqual(1, result[id]);
    }
}
