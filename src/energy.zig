//! Width and distance energies for substitutions (§10.2–10.5).
const std = @import("std");
const math = std.math;
const alg = @import("algebra.zig");
const Q = alg.Rational;
const finite = alg.Ops(f64).check;
const Allocator = std.mem.Allocator;

pub const Edge = struct {
    u: usize,
    v: usize,
    mass: Q,
    fn validate(e: Edge, n: usize) !void {
        if (e.u >= n or e.v >= n or e.u == e.v) return error.InvalidEdge;
        if (e.mass.num <= 0) return error.InvalidMass;
    }
};
pub const Metric = struct {
    n: usize,
    /// Row-major distances.
    data: []const f64,
    pub fn get(m: Metric, u: usize, v: usize) !f64 {
        if (u >= m.n or v >= m.n or try math.mul(usize, m.n, m.n) != m.data.len) return error.InvalidShape;
        const d = try finite(m.data[u * m.n + v]);
        if (d < 0) return error.InvalidDistance;
        return d;
    }
    pub fn energy(m: Metric, edges: []const Edge) !f64 {
        var sum: f64 = 0;
        for (edges) |e| {
            try e.validate(m.n);
            const d = try m.get(e.u, e.v);
            sum += e.mass.toFloat() * d * d;
        }
        return finite(sum);
    }
    /// Best nonnegative width vector of norm at most radius, for this
    /// particular metric. This is the dual optimizer used after (10.1).
    pub fn optimizer(m: Metric, a: Allocator, edges: []const Edge, radius: f64) ![]f64 {
        if (try finite(radius) < 0) return error.InvalidParameter;
        const t = @sqrt(try m.energy(edges));
        const out = try a.alloc(f64, edges.len);
        errdefer a.free(out);
        for (edges, out) |e, *w| w.* = if (t == 0) 0 else try finite(radius * e.mass.toFloat() * try m.get(e.u, e.v) / t);
        return out;
    }
    /// Required Poincaré constant on the given finite metric.
    pub fn portRatio(m: Metric, arcs: []const Edge) !f64 {
        if (m.n < 2 or arcs.len == 0) return error.InvalidShape;
        var total: f64 = 0;
        for (0..m.n) |i| for (0..m.n) |j| {
            const d = try m.get(i, j);
            total += d * d;
        };
        var sum: f64 = 0;
        for (arcs) |e| {
            try e.validate(m.n);
            const d = try m.get(e.u, e.v);
            sum += d * d;
        }
        if (total == 0) return 0;
        if (sum == 0) return math.inf(f64);
        return finite(total / sum * @as(f64, @floatFromInt(arcs.len)) / @as(f64, @floatFromInt(m.n * m.n)));
    }
};

/// Exact squared width norm, including parallel edges.
pub fn widthEnergy(edges: []const Edge, widths: []const usize) !Q {
    if (edges.len != widths.len) return error.InvalidShape;
    var sum = Q.zero;
    for (edges, widths) |e, w| {
        if (e.mass.num <= 0 or e.u == e.v) return error.InvalidEdge;
        const b = Q.int(w);
        sum = try sum.add(try (try b.mul(b)).div(e.mass));
    }
    return sum;
}
fn edge(u: usize, v: usize, num: i128, den: i128) Edge {
    return .{ .u = u, .v = v, .mass = Q.init(num, den) catch unreachable };
}
pub const six = struct {
    /// Point order A,B,C,D,M,N. The two halves are exactly the two sets of
    /// edges made local by placements 1 and 2.
    pub const demand = [_]Edge{ edge(0, 1, 1, 3), edge(2, 3, 1, 1) };
    pub const supply = [_]Edge{ edge(0, 2, 8, 31), edge(0, 4, 4, 31), edge(2, 4, 40, 93), edge(3, 5, 16, 31), edge(1, 2, 8, 31), edge(1, 5, 4, 31), edge(2, 5, 40, 93), edge(3, 4, 16, 31) };
    pub const J = Q.init(31, 16) catch unreachable;
    pub const Evaluation = struct {
        requested: Q,
        supplied: Q,
        /// J times supplied energy minus demand energy at coefficient 1/3.
        margin: Q,
        /// The same difference at the stronger AB coefficient 9/25.
        strengthened: Q,
    };

    /// Squared distances in A,B,C,D,M,N order. This checks one inequality
    /// on a symmetric nonnegative table. Whether it embeds into a CAT(0)
    /// space is separate.
    pub fn evaluate(table: @import("matrix.zig").Matrix(Q)) !Evaluation {
        if (table.rows != 6 or table.cols != 6 or table.data.len != 36) return error.InvalidShape;
        for (table.data, 0..) |q, i| {
            const row = i / 6;
            const col = i % 6;
            if (q.num < 0 or q.den <= 0 or !(try Q.init(q.num, q.den)).eql(q) or
                (row == col and q.num != 0) or !table.get(col, row).eql(q)) return error.InvalidDistance;
        }
        var a = Q.zero;
        var b = Q.zero;
        for (demand) |e| a = try a.add(try e.mass.mul(table.get(e.u, e.v)));
        for (supply) |e| b = try b.add(try e.mass.mul(table.get(e.u, e.v)));
        const margin = try (try J.mul(b)).sub(a);
        return .{ .requested = a, .supplied = b, .margin = margin, .strengthened = try margin.sub(try table.get(0, 1).mul(try Q.init(2, 75))) };
    }

    pub const Placement = struct {
        choice: u2,
        retained: Q,
        local: Q,
        pub fn image(p: Placement, role: usize) !usize {
            if (role >= 6) return error.InvalidIndex;
            return switch (p.choice) {
                1 => ([_]usize{ 0, 1, 0, 2, 0, 2 })[role],
                2 => ([_]usize{ 0, 1, 1, 2, 2, 1 })[role],
                else => error.InvalidPlacement,
            };
        }
    };
    /// One common choice over the disjoint union, with deterministic ties.
    pub fn choose(occurrences: []const [8]usize) !Placement {
        var a = Q.zero;
        var b = Q.zero;
        for (occurrences) |ws| {
            a = try a.add(try widthEnergy(supply[0..4], ws[0..4]));
            b = try b.add(try widthEnergy(supply[4..], ws[4..]));
        }
        if (a.order(b) == .lt) return .{ .choice = 2, .retained = a, .local = b };
        return .{ .choice = 1, .retained = b, .local = a };
    }
    pub fn shrink(j_prime: Q, loss: Q) !Q {
        if (j_prime.order(J) != .gt or loss.num < 0 or loss.order(Q.one) != .lt) return error.InvalidParameter;
        const factor = try j_prime.div(try Q.int(2).mul(try Q.one.sub(loss)));
        if (factor.order(Q.one) != .lt) return error.NoDecrease;
        return factor;
    }
};

/// Exact, balanced integer splitting. The first rem fields get an extra bit.
pub const Split = struct {
    fields: usize,
    base: usize,
    rem: usize,
    pub fn init(width: usize, fields: usize) !Split {
        if (fields == 0) return error.InvalidDimension;
        return .{ .fields = fields, .base = width / fields, .rem = width % fields };
    }
    pub fn widthAt(s: Split, i: usize) !usize {
        if (i >= s.fields) return error.InvalidIndex;
        return s.base + @as(usize, @intFromBool(i < s.rem));
    }
    pub fn squares(s: Split) u128 {
        const b: u128 = s.base;
        return s.fields * b * b + s.rem * (2 * b + 1);
    }
};
/// Smallest u with m² u² ≥ the given squared demand norm. No floating
/// ceiling errors at exact grid boundaries.
pub fn repetitions(norm2: Q, m: usize) !usize {
    if (norm2.num < 0 or m == 0) return error.InvalidParameter;
    const target = @as(u128, @intCast(norm2.num));
    if (target == 0) return 0;
    const d: u128 = @intCast(norm2.den);
    const mm = @as(u128, m) * m;
    const q = try math.divCeil(u128, try math.divCeil(u128, target, d), mm);
    const root = math.sqrt(q);
    return math.cast(usize, @as(u128, root) + @as(u128, @intFromBool(@as(u128, root) * root < q))) orelse error.Overflow;
}

pub const Arc = struct { from: usize, to: usize, shift: usize, widths: []const usize };
pub const Layout = struct {
    bases: usize,
    lanes: usize,
    /// One arc per outgoing slot. Widths are indexed by source lane.
    arcs: []const Arc,
    pub fn degree(g: Layout) !usize {
        if (g.bases < 2 or g.lanes == 0 or !math.isPowerOfTwo(g.lanes) or g.arcs.len == 0 or g.arcs.len % g.bases != 0) return error.InvalidShape;
        const d = g.arcs.len / g.bases;
        if (!math.isPowerOfTwo(d)) return error.InvalidDegree;
        return d;
    }
    pub fn loads(g: Layout, a: Allocator, m: usize) !Loads {
        const degree_ = try g.degree();
        const n = try math.mul(usize, g.bases, g.lanes);
        const counts = try a.alloc([2]usize, g.bases);
        defer a.free(counts);
        @memset(counts, .{ 0, 0 });
        const loads_ = try a.alloc(usize, n);
        errdefer a.free(loads_);
        @memset(loads_, m);
        var square: u256 = 0;
        var width: u128 = 0;
        const fields = try math.mul(usize, n, degree_);
        for (g.arcs) |arc| {
            if (arc.from >= g.bases or arc.to >= g.bases or arc.from == arc.to or arc.shift >= g.lanes or arc.widths.len != g.lanes) return error.InvalidArc;
            counts[arc.from][0] += 1;
            counts[arc.to][1] += 1;
            for (arc.widths, 0..) |w, lane| {
                width += w;
                square += @as(u256, w) * w;
                const i = arc.from * g.lanes + lane;
                const j = arc.to * g.lanes + (lane ^ arc.shift);
                loads_[i] = try math.add(usize, loads_[i], w);
                loads_[j] = try math.add(usize, loads_[j], w);
            }
        }
        for (counts) |count| if (count[0] != degree_ or count[1] != degree_) return error.InvalidDegree;
        return .{ .allocator = a, .data = loads_, .lanes = g.lanes, .width = width, .y_squared = square * fields, .base_load = m };
    }
};

pub const Loads = struct {
    allocator: Allocator,
    data: []usize,
    lanes: usize,
    width: u128,
    y_squared: u256,
    base_load: usize,
    pub fn deinit(s: *Loads) void {
        s.allocator.free(s.data);
        s.* = undefined;
    }
    pub fn at(s: Loads, base: usize) []const usize {
        return s.data[base * s.lanes ..][0..s.lanes];
    }
    pub const Stats = struct { sum: u128, mean_max: f64, rms: f64, max: usize };
    pub fn stats(s: Loads) Stats {
        var m1: f64 = 0;
        var max: usize = 0;
        var sum: u128 = 0;
        var sq: f64 = 0;
        for (0..s.data.len / s.lanes) |i| {
            var load: u128 = 0;
            for (s.at(i)) |x| {
                load += x;
                max = @max(max, x);
                const v: f64 = @floatFromInt(x);
                sq += v * v;
            }
            sum += load;
            m1 = @max(m1, @as(f64, @floatFromInt(load)) / @as(f64, @floatFromInt(s.lanes)));
        }
        return .{ .sum = sum, .mean_max = m1, .rms = @sqrt(sq / @as(f64, @floatFromInt(s.data.len))), .max = max };
    }
    pub fn tail(s: Loads, threshold: usize) u256 {
        var total: u256 = 0;
        for (s.data) |x| {
            const v: u256 = x -| threshold;
            total += v * v;
        }
        return total;
    }
};
test "a common placement discards at least half the exact energy" {
    var sum = Q.zero;
    for (six.supply[0..4]) |e| sum = try sum.add(e.mass);
    try std.testing.expectEqual(try Q.init(4, 3), sum);
    const p = try six.choose(&.{ .{ 1, 0, 0, 0, 1, 0, 0, 0 }, .{ 2, 0, 0, 0, 0, 0, 0, 0 }, .{ 0, 0, 0, 0, 1, 0, 0, 0 } });
    try std.testing.expectEqual(1, p.choice);
    try std.testing.expect(p.retained.order(p.local) == .lt);
    for (six.supply, 0..) |e, i| try std.testing.expectEqual(i < 4, try p.image(e.u) == try p.image(e.v));
    try std.testing.expect((try six.shrink(try Q.init(63, 32), try Q.init(1, 128))).order(Q.one) == .lt);
    try std.testing.expectError(error.NoDecrease, six.shrink(try Q.init(63, 32), try Q.init(1, 32)));
}
test "metric energy and dual optimizer on six Euclidean points" {
    const a = std.testing.allocator;
    const coords = [_]f64{ -3, 0, 5, 6, 8, 9 };
    var ds: [36]f64 = undefined;
    for (coords, 0..) |x, i| for (coords, 0..) |y, j| {
        ds[6 * i + j] = @abs(x - y);
    };
    const m: Metric = .{ .n = 6, .data = &ds };
    const energy = try m.energy(&six.supply);
    try std.testing.expect(try m.energy(&six.demand) <= six.J.toFloat() * energy);
    const w = try m.optimizer(a, &six.supply, 1.4);
    defer a.free(w);
    var dot: f64 = 0;
    for (six.supply, w) |e, width| dot += width * try m.get(e.u, e.v);
    try std.testing.expectApproxEqAbs(1.4 * @sqrt(energy), dot, 1e-12);
    try std.testing.expect(try m.portRatio(&six.supply) > 0);
}
test "integer variance and minimal number of templates" {
    for (1..30) |n| for (0..100) |w| {
        const s = try Split.init(w, n);
        var squares: u128 = 0;
        var total: usize = 0;
        for (0..n) |i| {
            const v = try s.widthAt(i);
            total += v;
            squares += v * v;
        }
        try std.testing.expectEqual(w, total);
        try std.testing.expectEqual(squares, s.squares());
        try std.testing.expect(4 * squares * n <= 4 * w * w + n * n);
    };
    try std.testing.expectEqual(0, try repetitions(Q.zero, 5));
    try std.testing.expectEqual(3, try repetitions(Q.int(225), 5));
    try std.testing.expectEqual(4, try repetitions(try Q.init(451, 2), 5));
}
test "load statistics include both endpoints and translate the incoming lane" {
    const g: Layout = .{ .bases = 2, .lanes = 2, .arcs = &.{ .{ .from = 0, .to = 1, .shift = 1, .widths = &.{ 1, 3 } }, .{ .from = 1, .to = 0, .shift = 0, .widths = &.{ 2, 4 } } } };
    var loads = try g.loads(std.testing.allocator, 1);
    defer loads.deinit();
    try std.testing.expectEqualSlices(usize, &.{ 4, 8, 6, 6 }, loads.data);
    try std.testing.expectEqual(120, loads.y_squared);
    try std.testing.expectEqual(24, loads.stats().sum);
    try std.testing.expectEqual(6, loads.stats().mean_max);
    try std.testing.expectEqual(4, loads.tail(6));
}

test "six-point bound with sharp AB coefficient in the Euclidean plane" {
    const coords = [_][2]i128{ .{ 2, 25 }, .{ 2, -25 }, .{ 0, 0 }, .{ 12, 0 }, .{ 6, 3 }, .{ 6, -3 } };
    var table = try @import("matrix.zig").Matrix(Q).init(std.testing.allocator, 6, 6);
    defer table.deinit();
    for (coords, 0..) |p, i| for (coords, 0..) |q, j| {
        const x = p[0] - q[0];
        const y = p[1] - q[1];
        table.set(i, j, Q.int(x * x + y * y));
    };
    const value = try six.evaluate(table);
    try std.testing.expect(value.requested.eql(try Q.init(2932, 3)));
    try std.testing.expect(value.margin.eql(try Q.init(200, 3)));
    try std.testing.expect(value.strengthened.eql(Q.zero));
    table.set(0, 1, Q.int(2800));
    try std.testing.expectError(error.InvalidDistance, six.evaluate(table));
    table.set(1, 0, Q.int(2800));
    try std.testing.expect((try six.evaluate(table)).margin.num < 0);
}
