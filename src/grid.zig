//! Rational width grids from §10.2. The supply net is independent of
//! the metric. A maximizer may subsequently be chosen for each metric.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const energy = @import("energy.zig");
const Q = @import("algebra.zig").Rational;
const finite = @import("algebra.zig").Ops(f64).check;

fn square(x: Q) !Q {
    return x.mul(x);
}

/// ⌈(d·w)/√q⌉ by integer comparison, with q>0. Each side
/// of the comparison has at most 4 machine-word and 127 fraction bits.
fn scaledCeiling(w: usize, d: usize, q: Q) !usize {
    if (q.num <= 0 or q.den <= 0 or d == 0) return error.InvalidParameter;
    const a: u512 = @intCast(q.num);
    const b: u512 = @intCast(q.den);
    const target = @as(u512, w) * w * d * d * b;
    var lo: usize = 0;
    var hi: usize = math.maxInt(usize);
    if (a * hi * hi < target) return error.Overflow;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        if (a * mid * mid >= target) hi = mid else lo = mid + 1;
    }
    return lo;
}

pub const Demand = struct {
    allocator: Allocator,
    grid: []usize,
    copies: usize,
    denominator: usize,
    /// Number of bits pinned to zero at each endpoint.
    padding: []usize,

    pub fn deinit(self: *Demand) void {
        self.allocator.free(self.grid);
        self.allocator.free(self.padding);
        self.* = undefined;
    }

    pub fn init(a: Allocator, edges: []const energy.Edge, widths: []const usize, d: usize, m: usize) !Demand {
        if (d == 0 or m == 0 or m % d != 0 or edges.len == 0) return error.InvalidParameter;
        const norm2 = try energy.widthEnergy(edges, widths);
        const copies = try energy.repetitions(norm2, m);
        const grid = try a.alloc(usize, widths.len);
        errdefer a.free(grid);
        const padding = try a.alloc(usize, widths.len);
        errdefer a.free(padding);
        for (widths, grid, padding) |w, *v, *pad| {
            v.* = if (copies == 0) 0 else try scaledCeiling(w, d, norm2);
            const n = try math.mul(usize, try math.mul(usize, v.*, m / d), copies);
            if (n < w) return error.InsufficientWidth;
            pad.* = n - w;
        }
        return .{ .allocator = a, .grid = grid, .copies = copies, .denominator = d, .padding = padding };
    }

    pub fn roundedEnergy(self: Demand, edges: []const energy.Edge) !Q {
        return (try energy.widthEnergy(edges, self.grid)).div(try square(Q.int(self.denominator)));
    }
};

/// Squared distance bound for rounding every coordinate by less than 1/d.
pub fn meshBound(edges: []const energy.Edge, d: usize) !Q {
    if (d == 0) return error.InvalidParameter;
    var sum = Q.zero;
    for (edges) |e| {
        if (e.mass.num <= 0 or e.u == e.v) return error.InvalidEdge;
        sum = try sum.add(try Q.one.div(e.mass));
    }
    return sum.div(try square(Q.int(d)));
}

pub const Net = struct {
    allocator: Allocator,
    edges: []const energy.Edge,
    denominator: usize,
    widths: []usize,

    pub fn deinit(self: *Net) void {
        self.allocator.free(self.widths);
        self.* = undefined;
    }
    pub fn count(self: Net) usize {
        return self.widths.len / self.edges.len;
    }
    pub fn at(self: Net, i: usize) ![]const usize {
        if (i >= self.count()) return error.InvalidIndex;
        return self.widths[i * self.edges.len ..][0..self.edges.len];
    }

    /// Enumerate the nonnegative lattice ball by prefix energies, pruning
    /// on an exact comparison. The edge list must remain valid for the net.
    pub fn init(a: Allocator, edges: []const energy.Edge, d: usize, radius: Q, limit: usize) !Net {
        if (edges.len == 0 or radius.num < 0) return error.InvalidParameter;
        _ = try meshBound(edges, d);
        const cap = try square(try radius.mul(Q.int(d)));
        const word = try a.alloc(usize, edges.len);
        defer a.free(word);
        const sums = try a.alloc(Q, try math.add(usize, edges.len, 1));
        defer a.free(sums);
        var all: std.ArrayList(usize) = .empty;
        errdefer all.deinit(a);
        var j: usize = 0;
        word[0] = 0;
        sums[0] = Q.zero;
        while (true) {
            const next = try sums[j].add(try (try square(Q.int(word[j]))).div(edges[j].mass));
            if (next.order(cap) == .gt) {
                if (j == 0) break;
                j -= 1;
            } else if (j + 1 == edges.len) {
                if (all.items.len / word.len == limit) return error.NetTooLarge;
                try all.appendSlice(a, word);
            } else {
                j += 1;
                sums[j] = next;
                word[j] = 0;
                continue;
            }
            word[j] = try math.add(usize, word[j], 1);
        }
        return .{ .allocator = a, .edges = edges, .denominator = d, .widths = try all.toOwnedSlice(a) };
    }

    pub fn best(self: Net, metric: energy.Metric) !struct { index: usize, value: f64 } {
        var best_index: usize = 0;
        var result: f64 = 0;
        for (0..self.count()) |i| {
            var amount: f64 = 0;
            for (self.edges, try self.at(i)) |e, w| amount += try metric.get(e.u, e.v) * @as(f64, @floatFromInt(w));
            if (amount > result) {
                result = try finite(amount);
                best_index = i;
            }
        }
        return .{ .index = best_index, .value = result / @as(f64, @floatFromInt(self.denominator)) };
    }
};

test "upper demand rounding pins exactly the unused suffix, including the zero demand" {
    const a = std.testing.allocator;
    const edges = &[_]energy.Edge{ .{ .u = 0, .v = 1, .mass = .one }, .{ .u = 1, .v = 2, .mass = .one } };
    var p = try Demand.init(a, edges, &.{ 3, 4 }, 10, 10);
    defer p.deinit();
    try std.testing.expectEqualSlices(usize, &.{ 6, 8 }, p.grid);
    try std.testing.expectEqualSlices(usize, &.{ 3, 4 }, p.padding);
    try std.testing.expect((try p.roundedEnergy(edges)).eql(Q.one));
    var q = try Demand.init(a, edges, &.{ 0, 0 }, 10, 20);
    defer q.deinit();
    try std.testing.expectEqual(0, q.copies);
    try std.testing.expectEqual(@as(usize, 8), try scaledCeiling(1, 10, Q.int(2)));
}

test "one rational net supplies a near-dual optimizer at several metrics" {
    const a = std.testing.allocator;
    const edges = &[_]energy.Edge{ .{ .u = 0, .v = 1, .mass = .one }, .{ .u = 1, .v = 2, .mass = .one } };
    var net = try Net.init(a, edges, 10, Q.one, 200);
    defer net.deinit();
    const eps = @sqrt((try meshBound(edges, 10)).toFloat());
    for (0..net.count()) |i| try std.testing.expect((try energy.widthEnergy(edges, try net.at(i))).order(Q.int(100)) != .gt);
    for ([_]f64{ 0, 1, 2, 3, 4, 6, 12 }) |x| {
        const metric = energy.Metric{ .n = 3, .data = &.{ 0, x, x + 4, x, 0, 4, x + 4, 4, 0 } };
        const t = @sqrt(try metric.energy(edges));
        const best = try net.best(metric);
        try std.testing.expect(best.value >= t * (1 - eps) and best.value <= t + 1e-12);
        if (x == 3) try std.testing.expectEqualSlices(usize, &.{ 6, 8 }, try net.at(best.index));
    }
    try std.testing.expectError(error.NetTooLarge, Net.init(a, edges, 10, Q.one, 1));
}

/// floor(d sqrt(x)) by the same integer comparison as the upper grid.
fn floorRoot(x: Q, d: usize) !usize {
    if (x.num < 0 or x.den <= 0 or d == 0) return error.InvalidParameter;
    const z = @as(u512, @intCast(x.num)) * d * d;
    const h: u512 = @intCast(x.den);
    var lo: u512 = 0;
    var hi: u512 = @as(u512, math.maxInt(usize)) + 1;
    if (hi * hi * h <= z) return error.Overflow;
    while (hi > lo + 1) {
        const mid = (lo + hi) / 2;
        if (mid * mid * h <= z) lo = mid else hi = mid;
    }
    return @intCast(lo);
}

fn unitUpper(edges: []const energy.Edge) !Q {
    const x = try meshBound(edges, 1);
    const n = try floorRoot(x, 1);
    if ((try square(Q.int(n))).eql(x)) return Q.int(n);
    return Q.int(@as(i128, n) + 1);
}

fn total(edges: []const energy.Edge, squared: []const Q) !Q {
    if (edges.len != squared.len) return error.InvalidShape;
    var sum = Q.zero;
    for (edges, squared) |edge, value| {
        if (value.num < 0 or value.den <= 0) return error.InvalidDistance;
        sum = try sum.add(try edge.mass.mul(value));
    }
    return sum;
}

/// A finite ball described by its exact membership test. This keeps
/// the same menu for every price without allocating its Cartesian box.
pub const Advice = struct {
    demand_edges: []const energy.Edge,
    supply_edges: []const energy.Edge,
    coefficient: Q,
    upper: Q,
    radius: Q,
    with_selector: Q,
    demand_unit: Q,
    supply_unit: Q,
    denominator: usize,

    pub fn init(p: []const energy.Edge, q: []const energy.Edge, j: Q, upper: Q) !Advice {
        if (p.len == 0 or q.len == 0 or j.num < 0 or j.den <= 0 or upper.den <= 0 or upper.order(j) != .gt)
            return error.InvalidParameter;
        const a = try unitUpper(p);
        const b = try unitUpper(q);
        var scale: usize = 1;
        while (true) : (scale = try math.mul(usize, scale, 2)) {
            const n: i128 = try floorRoot(j, scale);
            const root = try Q.init(n + 1, scale);
            const r = try Q.init(n + 2, scale);
            const s = try Q.init(n + 3, scale);
            if ((try square(s)).order(upper) != .lt) continue;
            // d * (r - root) ≥ root * ||1||_p + ||1||_q
            const needed = try (try (try root.mul(a)).add(b)).mul(Q.int(scale));
            const d = try math.divCeil(i128, needed.num, needed.den);
            return .{
                .demand_edges = p,
                .supply_edges = q,
                .coefficient = j,
                .upper = upper,
                .radius = r,
                .with_selector = s,
                .demand_unit = a,
                .supply_unit = b,
                .denominator = math.cast(usize, d) orelse return error.Overflow,
            };
        }
    }

    pub fn verify(self: Advice) !void {
        if (self.denominator == 0 or self.radius.num <= 0 or self.with_selector.order(self.radius) != .gt or
            self.coefficient.num < 0 or (try square(self.with_selector)).order(self.upper) != .lt)
            return error.InvalidParameter;
        if (self.demand_unit.num < 0 or self.supply_unit.num < 0 or
            (try square(self.demand_unit)).order(try meshBound(self.demand_edges, 1)) == .lt or
            (try square(self.supply_unit)).order(try meshBound(self.supply_edges, 1)) == .lt) return error.InvalidBound;
        const d = Q.int(self.denominator);
        const u = try self.radius.sub(try self.supply_unit.div(d));
        const v = try Q.one.add(try self.demand_unit.div(d));
        if (u.num < 0 or (try square(u)).order(try self.coefficient.mul(try square(v))) == .lt) return error.InvalidBound;
    }

    pub fn contains(self: Advice, row: []const usize) !bool {
        const limit = try square(try self.radius.mul(Q.int(self.denominator)));
        return (try energy.widthEnergy(self.supply_edges, row)).order(limit) != .gt;
    }

    /// Inputs are squared distances on the two edge lists. The common
    /// optimizer is rounded down without extracting any real square roots.
    pub fn select(self: Advice, a: Allocator, y: []const Q, z: []const Q) ![]usize {
        try self.verify();
        const cost = try total(self.demand_edges, y);
        const supply = try total(self.supply_edges, z);
        if (cost.order(try self.coefficient.mul(supply)) == .gt) return error.MetricBoundFailed;
        const row = try a.alloc(usize, z.len);
        errdefer a.free(row);
        for (self.supply_edges, z, row) |e, v, *out| {
            const factor = try square(try self.radius.mul(e.mass));
            out.* = if (supply.num == 0) 0 else try floorRoot(try (try factor.mul(v)).div(supply), self.denominator);
        }
        if (!try self.contains(row)) return error.InvalidBound;
        return row;
    }

    /// Least multiple of the denominator that reserves s selector bits.
    pub fn scaleFor(self: Advice, s: usize) !usize {
        try self.verify();
        const margin = try self.with_selector.sub(self.radius);
        const spend = try self.supply_unit.mul(Q.int(s));
        const times = try spend.div(try margin.mul(Q.int(self.denominator)));
        const copies = @max(1, try math.divCeil(i128, times.num, times.den));
        return math.mul(usize, math.cast(usize, copies) orelse return error.Overflow, self.denominator);
    }

    /// C in (10.2) for at most correction_rate extra bits per unit of
    /// correction weight. The selector cost is accounted for separately.
    pub fn loss(self: Advice, correction_rate: Q) !Q {
        if (correction_rate.num < 0 or correction_rate.den <= 0) return error.InvalidParameter;
        try self.verify();
        const s2 = try square(self.with_selector);
        const c2 = try square(try self.supply_unit.mul(correction_rate));
        const max = if (s2.order(c2) == .lt) c2 else s2;
        return (try (try Q.int(2).mul(self.upper)).mul(max)).div(try self.upper.sub(s2));
    }
};

test "one implicit finite menu selects a rational row for every six-point line placement" {
    const t = std.testing;
    const a = t.allocator;
    const six = energy.six;
    const g = try Advice.init(&six.demand, &six.supply, six.J, try Q.init(63, 32));
    try g.verify();
    const scale = try g.scaleFor(12);
    try t.expect(scale % g.denominator == 0);
    try t.expect((try g.loss(Q.int(2))).num > 0);
    var bad = g;
    bad.denominator = 1;
    try t.expectError(error.InvalidBound, bad.verify());
    for (0..729) |code| {
        var tmp = code;
        var x: [6]i128 = undefined;
        for (&x) |*v| {
            v.* = tmp % 3;
            tmp /= 3;
        }
        var y: [2]Q = undefined;
        var z: [8]Q = undefined;
        for (six.demand, &y) |e, *v| v.* = try square(Q.int(x[e.u] - x[e.v]));
        for (six.supply, &z) |e, *v| v.* = try square(Q.int(x[e.u] - x[e.v]));
        const row = try g.select(a, &y, &z);
        defer a.free(row);
        try t.expect(try g.contains(row));
        const widths = [2]usize{ code % 19, code / 19 };
        var dem = try Demand.init(a, &six.demand, &widths, g.denominator, scale);
        defer dem.deinit();
        var paid: usize = 0;
        var wanted: usize = 0;
        for (dem.grid, y) |v, s| wanted += v * try floorRoot(s, 1);
        for (row, z) |v, s| paid += v * try floorRoot(s, 1);
        try t.expect(paid >= wanted);
    }
    try t.expectError(error.MetricBoundFailed, g.select(a, &.{ Q.one, Q.zero }, &([_]Q{Q.zero} ** 8)));
}
