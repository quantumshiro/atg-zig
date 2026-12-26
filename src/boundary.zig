//! §7.2. Remote planar poles, signed decoding and the finite-H copy cost.
//! Incoming lists use the original angular order of gaussian.chambers.
//! Splitting again by the coordinate axes is handled internally.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const alg = @import("algebra.zig");
const geometry = @import("geometry.zig");
const Plane = geometry.Plane;
const Point = geometry.Point;
const gaussian = @import("gaussian.zig");
const flux_search = @import("flux.zig");
const layout = @import("layout.zig");
const Tensor = @import("tensor.zig").Tensor;
const finite = alg.Ops(f64).check;

fn sameSector(x: Point, y: Point, normals: []const Point) bool {
    if ((x[1] < 0) != (y[1] < 0)) return false;
    for (normals) |n| {
        if ((Plane.dot(x, n) < 0) != (Plane.dot(y, n) < 0)) return false;
    }
    return true;
}

fn signedPole(g: Point, normals: []const Point, scale: f64) !Point {
    var v: Point = .{ 0, 0 };
    for (normals) |n| {
        const norm = try finite(Plane.norm(n));
        if (norm == 0) continue;
        const unit: Point = .{ n[0] / norm, n[1] / norm };
        const dot = Plane.dot(g, unit);
        if (dot == 0) return error.PrecisionLoss;
        v = if (dot > 0) Plane.add(v, unit) else Plane.sub(v, unit);
    }
    v = Plane.scale(v, scale);
    try Plane.validate(&.{v});
    return v;
}

fn word(dims: []const usize, coordinates: []const usize, legs: []const usize) usize {
    var k: usize = 0;
    for (legs) |j| k = k * dims[j] + coordinates[j];
    return k;
}

pub const Estimate = struct {
    /// a Δ(P), where a is the log of the signed support size.
    pole_price: f64,
    copy_cost: f64,
    /// Exact formula at finite H, approaching flux as H grows.
    gain: f64,
    flux: f64,
};

pub const Plan = struct {
    allocator: Allocator,
    dims: []usize,
    points: []Point,
    poles: []Point,
    incoming: [][]usize,
    signs: []i8,
    /// Independent lookup table for the incoming word at each pole.
    decoder: []usize,
    flux: f64,

    /// Find the maximum-flux rule and compile its planar signed decoder.
    /// Only adjacent hull vertices can exchange places as the maximizer.
    pub fn optimal(a: Allocator, b: Tensor(i64), xs: []const Point, limits: flux_search.Limits) !Plan {
        var poly = try flux_search.optimize(2, a, b, xs, limits);
        defer poly.deinit();
        const hull = try geometry.hull(a, poly.vectors);
        defer a.free(hull);
        const n = if (hull.len > 2) hull.len else hull.len - 1;
        const normals = try a.alloc(Point, n);
        defer a.free(normals);
        for (normals, 0..) |*v, j| {
            v.* = Plane.sub(poly.vectors[hull[j]], poly.vectors[hull[(j + 1) % hull.len]]);
        }
        const sectors = try gaussian.chambers(a, normals);
        defer a.free(sectors);
        const inputs = try a.alloc([]const usize, sectors.len);
        defer a.free(inputs);
        for (sectors, inputs) |sector, *legs| legs.* = (try poly.incoming(sector.direction)).legs;
        return init(a, b, xs, normals, inputs);
    }

    pub fn deinit(self: *Plan) void {
        const a = self.allocator;
        a.free(self.dims);
        a.free(self.points);
        a.free(self.poles);
        for (self.incoming) |legs| a.free(legs);
        a.free(self.incoming);
        a.free(self.signs);
        a.free(self.decoder);
        self.* = undefined;
    }

    pub fn init(a: Allocator, b: Tensor(i64), xs: []const Point, normals: []const Point, incoming: []const []const usize) !Plan {
        const flux = try gaussian.flux(a, b, xs, normals, incoming);
        const coarse = try gaussian.chambers(a, normals);
        defer a.free(coarse);
        const refined = try a.alloc(Point, try math.add(usize, normals.len, 2));
        defer a.free(refined);
        @memcpy(refined[0..normals.len], normals);
        refined[normals.len] = .{ 1, 0 };
        refined[normals.len + 1] = .{ 0, 1 };
        const sectors = try gaussian.chambers(a, refined);
        defer a.free(sectors);
        const poles = try a.alloc(Point, sectors.len);
        errdefer a.free(poles);
        const legs = try a.alloc([]usize, sectors.len);
        errdefer a.free(legs);
        var done: usize = 0;
        errdefer for (legs[0..done]) |s| a.free(s);
        var radius: f64 = 0;
        for (xs) |x| radius = @max(radius, try finite(Plane.norm(x)));
        const scale = try finite(@max(1, 2 * radius));
        for (sectors, 0..) |sector, k| {
            poles[k] = try signedPole(sector.direction, refined, scale);
            for (coarse, 0..) |cell, i| {
                if (sameSector(sector.direction, cell.direction, normals)) {
                    legs[k] = try a.dupe(usize, incoming[i]);
                    done += 1;
                    break;
                }
            } else return error.PrecisionLoss;
        }
        for (sectors, 0..) |sector, k| {
            const value = try finite(Plane.dot(sector.direction, poles[k]));
            if (value <= radius) return error.PrecisionLoss;
            for (poles, 0..) |other, j| {
                if (k != j and Plane.dot(sector.direction, other) >= value) return error.PrecisionLoss;
            }
        }
        const n = b.supportSize();
        const signs = try a.alloc(i8, n);
        errdefer a.free(signs);
        const decoder = try a.alloc(usize, try math.mul(usize, n, poles.len));
        errdefer a.free(decoder);
        const coords = try a.alloc(usize, b.dims.len);
        defer a.free(coords);
        var v: usize = 0;
        for (b.data, 0..) |s, i| {
            if (s == 0) continue;
            signs[v] = @intCast(s);
            try layout.decode(b.dims, i, coords);
            // gaussian.flux has verified bijectivity for each list.
            for (legs, 0..) |set, p| decoder[p * n + word(b.dims, coords, set)] = v;
            v += 1;
        }
        const dims = try a.dupe(usize, b.dims);
        errdefer a.free(dims);
        const points = try a.dupe(Point, xs);
        return .{ .allocator = a, .poles = poles, .incoming = legs, .points = points, .dims = dims, .signs = signs, .decoder = decoder, .flux = flux };
    }

    /// Map a basis index to the point read by each pole. Returns the
    /// multiplier applied by exactly one pole, also off the ideal support.
    pub fn decodeInto(self: Plan, coords: []const usize, out: []usize) !i8 {
        if (out.len != self.poles.len) return error.InvalidShape;
        _ = try layout.encode(self.dims, coords);
        for (out, self.incoming, 0..) |*x, set, p| {
            x.* = self.decoder[p * self.signs.len + word(self.dims, coords, set)];
        }
        return self.signs[out[0]];
    }

    /// Sum over erased indices. This dense map costs n^number_of_poles
    /// entries; decodeInto is the sparse alternative.
    pub fn apply(self: Plan, comptime K: type, a: Allocator, t: Tensor(K)) !Tensor(K) {
        if (!std.mem.eql(usize, self.dims, t.dims)) return error.InvalidShape;
        const out = try a.alloc(usize, self.poles.len);
        defer a.free(out);
        @memset(out, self.signs.len);
        var y = try Tensor(K).init(a, out);
        errdefer y.deinit();
        const coords = try a.alloc(usize, self.dims.len);
        defer a.free(coords);
        const R = alg.Ops(K);
        for (t.data, 0..) |x, i| {
            if (R.eql(x, R.zero)) continue;
            try layout.decode(self.dims, i, coords);
            const s = try self.decodeInto(coords, out);
            const j = try layout.encode(y.dims, out);
            y.data[j] = try R.add(y.data[j], if (s > 0) x else try R.neg(x));
        }
        return y;
    }

    /// Compare the value of the outer diagonal with the midpoint cost
    /// and the telescoping sum of all copying increments (before M).
    pub fn estimate(self: Plan, a: Allocator, H: f64) !Estimate {
        if (!math.isFinite(H) or H < 0 or H + 1 == H) return error.InvalidParameter;
        const n = self.poles.len;
        const cloud = try a.alloc(Point, try math.mul(usize, 2, n));
        defer a.free(cloud);
        const price = try geometry.delta(a, self.poles) * @log2(@as(f64, @floatFromInt(self.signs.len)));
        var cost: f64 = 0;
        for (self.points, self.dims, 0..) |x, d, j| {
            if (d == 1) continue;
            var last = n;
            for (self.poles, self.incoming, 0..) |v, legs, i| {
                cloud[i] = Plane.add(Plane.scale(v, H), x);
                if (layout.contains(legs, j)) {
                    cloud[last] = Plane.scale(v, H + 1);
                    last += 1;
                }
            }
            const inc = try geometry.delta(a, cloud[0..last]) - try geometry.delta(a, cloud[0..n]);
            cost += @log2(@as(f64, @floatFromInt(d))) * inc;
        }
        return .{ .flux = self.flux, .pole_price = try finite(price), .copy_cost = try finite(cost), .gain = try finite(price - cost) };
    }
};

test "two chambers refine to four poles and decode a signed permutation wire" {
    const a = std.testing.allocator;
    var b = try Tensor(i64).fromSlice(a, &.{ 2, 2 }, &.{ 0, -1, 1, 0 });
    defer b.deinit();
    var plan = try Plan.init(a, b, &.{ .{ -1, 0 }, .{ 1, 0 } }, &.{.{ 1, 0 }}, &.{ &.{1}, &.{0}, &.{0}, &.{1} });
    defer plan.deinit();
    try std.testing.expectEqual(4, plan.poles.len);
    var y = try plan.apply(i64, a, b);
    defer y.deinit();
    for (y.data, 0..) |z, i| try std.testing.expectEqual(@as(i64, @intFromBool(i == 0 or i == 15)), z);
    const first = try plan.estimate(a, 1);
    const last = try plan.estimate(a, 10000);
    try std.testing.expectApproxEqAbs(@as(f64, 2), last.flux, 1e-12);
    try std.testing.expectApproxEqAbs(last.flux, last.gain, 1e-3);
    try std.testing.expect(@abs(last.gain - last.flux) < @abs(first.gain - first.flux));
    b.data[0] = 8;
    var z = try plan.apply(i64, a, b);
    defer z.deinit();
    for (z.data, y.data) |v, w| try std.testing.expect(@mod(v - w, 8) == 0);
}

test "incoming checksum readers decode even parity and reject non-determining input" {
    const a = std.testing.allocator;
    var b = try Tensor(i64).fromSlice(a, &.{ 2, 2, 2 }, &.{ 1, 0, 0, -1, 0, 1, 1, 0 });
    defer b.deinit();
    const points = &[_]Point{ .{ 0, 0 }, .{ 1, 0 }, .{ 0, 1 } };
    var plan = try Plan.init(a, b, points, &.{}, &.{ &.{ 0, 2 }, &.{ 1, 2 } });
    defer plan.deinit();
    var y = try plan.apply(i64, a, b);
    defer y.deinit();
    for (y.data, 0..) |v, i| try std.testing.expectEqual(@as(i64, @intFromBool(i % 85 == 0)), v);
    try std.testing.expectError(error.NotDetermining, Plan.init(a, b, points, &.{}, &.{ &.{0}, &.{ 1, 2 } }));
}

test "automatic decoder attains the width of the determining-set polytope" {
    const a = std.testing.allocator;
    var b = try Tensor(i64).fromSlice(a, &.{ 2, 2, 2 }, &.{ 1, 0, 0, -1, 0, 1, 1, 0 });
    defer b.deinit();
    const sites = [_]Point{ .{ 0, 0 }, .{ 1, 0 }, .{ 0, 1 } };
    var p = try Plan.optimal(a, b, &sites, .{});
    defer p.deinit();
    try std.testing.expectApproxEqAbs(1.0 + @sqrt(0.5), p.flux, 1e-12);
    const out = try a.alloc(usize, p.poles.len);
    defer a.free(out);
    var k: usize = 0;
    for (b.data, 0..) |v, i| {
        if (v == 0) continue;
        var c: [3]usize = undefined;
        try layout.decode(b.dims, i, &c);
        try std.testing.expectEqual(v, try p.decodeInto(&c, out));
        for (out) |j| try std.testing.expectEqual(k, j);
        k += 1;
    }
}
