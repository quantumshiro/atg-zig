//! The layered, undirected core graph. Neighbor queries are lazy so a
//! bounded ball can be explored without allocating every padded column.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const Plan = @import("probe_plan.zig").Plan;
const joins = @import("probe_joins.zig");
const Route = @import("probe_route.zig").Route;
const Packing = @import("probe_pack.zig").Packing;
const Index = std.AutoHashMap(usize, usize);

pub const Kind = enum { radial, diagonal, cable, join, tile, catalyst, data, signed, probe };
pub const Neighbor = struct { site: usize, kind: Kind, forward: bool };
pub const Term = struct {
    u: usize,
    v: usize,
    kind: Kind,
    /// Meaningful for data and signed pair occurrences.
    index: usize = 0,

    pub fn equality(t: Term) bool {
        return switch (t.kind) {
            .catalyst, .data, .signed => true,
            else => false,
        };
    }
    pub fn demand(t: Term) bool {
        return t.kind == .data or t.kind == .signed;
    }
};

const Reverse = struct {
    starts: []usize = &.{},
    entries: []usize = &.{},
    fn init(a: Allocator, graph: joins.Graph, m: usize) !Reverse {
        if (graph == .complete) return .{};
        const table = graph.sparse;
        const starts = try a.alloc(usize, m + 1);
        errdefer a.free(starts);
        @memset(starts, 0);
        const entries = try a.alloc(usize, table.targets.len);
        for (table.targets) |j| starts[j] += 1;
        for (0..m) |i| starts[i + 1] += starts[i];
        for (0..m) |ri| {
            const i = m - ri - 1;
            for (table.row(i)) |j| {
                starts[j] -= 1;
                entries[starts[j]] = i;
            }
        }
        return .{ .starts = starts, .entries = entries };
    }
    fn deinit(r: *Reverse, a: Allocator) void {
        a.free(r.starts);
        a.free(r.entries);
        r.* = undefined;
    }
    fn row(r: Reverse, i: usize) []const usize {
        return r.entries[r.starts[i]..r.starts[i + 1]];
    }
};

pub const Installed = struct {
    /// A matching from input slots to output slots, tested only when
    /// both centers already belong to the induced core ball.
    links: Index,
    pub fn init(a: Allocator, p: Plan, r: Route, j: joins.Joins, z: Packing, marks: []const ?usize) !Installed {
        try z.verify(a, p, r, j, marks);
        var out = Index.init(a);
        errdefer out.deinit();
        for (0..z.count()) |i| {
            const e = try z.probe(r, i);
            try out.putNoClobber(e.src, e.dst);
        }
        return .{ .links = out };
    }
    pub fn deinit(z: *Installed) void {
        z.links.deinit();
        z.* = undefined;
    }
};

/// ceil(sqrt(2) M), including M close to the largest machine word.
pub fn diagonal(m: usize) u128 {
    const x = 2 * @as(u256, m) * m;
    const f = math.sqrt(x);
    return @as(u128, @intCast(f)) + @as(u128, @intFromBool(@as(u256, f) * f < x));
}

const Side = enum { input, output };
const List = std.ArrayList(Neighbor);
fn add(a: Allocator, buf: *List, site: usize, kind: Kind, forward: bool) !void {
    try buf.append(a, .{ .site = site, .kind = kind, .forward = forward });
}

pub const Core = struct {
    /// The plan, route and advice must outlive the core.
    plan: Plan,
    route: Route,
    tables: joins.Joins,
    k: usize,
    m: usize,
    diagonal_cap: u128,
    layers: usize,
    columns: usize,
    roots: usize,
    demands: usize,
    incoming: Index,
    outgoing: Index,
    outer: Reverse,
    middle: Reverse,

    pub fn init(a: Allocator, p: Plan, r: Route, j: joins.Joins, k: usize, m: usize) !Core {
        if (k == 0 or m == 0) return error.InvalidDimension;
        try r.validateAll(a, p);
        try j.validate(p);
        const layers = try math.add(usize, 1, try math.mul(usize, 2, k));
        const columns = try math.mul(usize, 2, try math.add(usize, p.n, p.positions));
        const roots = try math.mul(usize, layers, columns);
        const demands = try math.add(usize, p.n, try math.mul(usize, layers - 1, p.tiles));
        var incoming = Index.init(a);
        errdefer incoming.deinit();
        var outgoing = Index.init(a);
        errdefer outgoing.deinit();
        for (r.tiles, 0..) |pair, i| {
            try incoming.putNoClobber(pair.src, i);
            try outgoing.putNoClobber(pair.dst, i);
        }
        var outer = try Reverse.init(a, j.outer, p.stages[0].width);
        errdefer outer.deinit(a);
        const middle = try Reverse.init(a, j.central, p.stages[p.levels].width);
        return .{ .plan = p, .route = r, .tables = j, .k = k, .m = m, .diagonal_cap = diagonal(m), .layers = layers, .columns = columns, .roots = roots, .demands = demands, .incoming = incoming, .outgoing = outgoing, .outer = outer, .middle = middle };
    }

    pub fn deinit(c: *Core, a: Allocator) void {
        c.incoming.deinit();
        c.outgoing.deinit();
        c.outer.deinit(a);
        c.middle.deinit(a);
        c.* = undefined;
    }

    pub fn radius(c: Core) !usize {
        const h = math.cast(usize, try c.plan.spec.chain(c.k)) orelse return error.Overflow;
        return math.add(usize, 1, try math.mul(usize, 3, try math.add(usize, c.plan.stages.len, h)));
    }

    pub fn center(c: Core, slot: usize, side: Side) !usize {
        if (slot >= c.plan.positions) return error.InvalidIndex;
        return c.site(slot, side, 0);
    }
    fn site(c: Core, slot: usize, side: Side, layer: usize) usize {
        return (2 * (c.plan.n + slot) + @as(usize, @intFromEnum(side))) * c.layers + layer;
    }
    pub fn source(c: Core, word: usize) !usize {
        if (word >= c.plan.n) return error.InvalidIndex;
        return word * c.layers;
    }
    pub fn target(c: Core, word: usize) !usize {
        if (word >= c.plan.n) return error.InvalidIndex;
        return (c.plan.n + word) * c.layers;
    }
    pub fn cap(c: Core, kind: Kind) !u128 {
        return switch (kind) {
            .radial => c.m,
            .diagonal => c.diagonal_cap,
            .cable, .join => 0,
            .tile, .probe => 1,
            .catalyst => 2 * @as(u128, c.m),
            .data, .signed => error.DemandNeedsArray,
        };
    }
    pub fn index(c: Core, slot: usize) !usize {
        if (slot >= c.plan.positions) return error.InvalidIndex;
        var lo: usize = 0;
        var hi: usize = c.plan.stages.len;
        while (hi - lo > 1) {
            const mid = lo + (hi - lo) / 2;
            if (c.plan.stages[mid].first <= slot) lo = mid else hi = mid;
        }
        return lo;
    }
    fn edges(c: Core, a: Allocator, z: *List, x: usize) !void {
        const col = x / c.layers;
        const layer = x % c.layers;
        const base = x - layer;
        if (layer == 0) {
            for (1..c.layers) |i| try add(a, z, base + i, .radial, true);
        } else {
            try add(a, z, base, .radial, false);
            for (1..c.layers) |i| if ((i - 1) / 2 != (layer - 1) / 2)
                try add(a, z, base + i, .diagonal, layer < i);
        }
        const p = c.plan;
        if (col < p.n) return add(a, z, c.site(try p.start(col), .input, layer), .cable, true);
        if (col < 2 * p.n) return add(a, z, c.site(try p.finish(col - p.n), .output, layer), .cable, false);
        const slot = (col - 2 * p.n) / 2;
        const j = try c.index(slot);
        const s = p.stages[j];
        const offset = (slot - s.first) % s.width;
        const output = col % 2 == 1;
        if (output) {
            if (c.outgoing.get(slot)) |i| try add(a, z, c.site(c.route.tiles[i].src, .input, layer), .tile, false);
            if (j == p.stages.len - 1) {
                if (try p.old(s, slot)) |i| try add(a, z, (try c.target(i)) + layer, .cable, true);
            } else if (try p.next(j, slot)) |i| try add(a, z, c.site(i, .input, layer), .cable, true);
        } else {
            if (c.incoming.get(slot)) |i| try add(a, z, c.site(c.route.tiles[i].dst, .output, layer), .tile, true);
            if (j == 0) {
                if (try p.old(s, slot)) |i| try add(a, z, (try c.source(i)) + layer, .cable, false);
            } else if (try p.previous(j, slot)) |i| try add(a, z, c.site(i, .output, layer), .cable, false);
        }
        const other: Side = if (output) .input else .output;
        const graph = c.tables.graph(p, j);
        if (graph == .complete) {
            for (0..s.width) |i| try add(a, z, c.site(slot - offset + i, other, layer), .join, output);
        } else {
            const rev = if (j == p.levels) c.middle else c.outer;
            const row = if (output) graph.sparse.row(offset) else rev.row(offset);
            for (row) |i| try add(a, z, c.site(slot - offset + i, other, layer), .join, output);
        }
    }
    /// Core edges in both directions. Catalyst identities, demand pairs
    /// and installed probes are constraints and do not extend this list.
    pub fn neighbors(c: Core, a: Allocator, x: usize) ![]Neighbor {
        if (x >= c.roots) return error.InvalidIndex;
        var result: List = .empty;
        errdefer result.deinit(a);
        try c.edges(a, &result, x);
        return result.toOwnedSlice(a);
    }
};

test "ceiling of the diagonal is computed before float conversion" {
    const t = std.testing;
    try t.expectEqual(0, diagonal(0));
    try t.expectEqual(15, diagonal(10));
    const m = math.maxInt(usize);
    const d = diagonal(m);
    try t.expect(@as(u256, d) * d >= 2 * @as(u256, m) * m);
    try t.expect(@as(u256, d - 1) * (d - 1) < 2 * @as(u256, m) * m);
}

test "symmetric core adjacency includes idle slots, catalysts stay out" {
    const t = std.testing;
    const a = t.allocator;
    var p = try Plan.init(a, 1, 1, .small);
    defer p.deinit(a);
    var r = try Route.init(a, p, &.{ 1, 0 });
    defer r.deinit(a);
    const j = joins.Joins{ .outer = .{ .sparse = .{ .starts = &.{ 0, 2, 3 }, .targets = &.{ 0, 1, 0 } } } };
    var c = try Core.init(a, p, r, j, 2, 11);
    defer c.deinit(a);
    try t.expectEqual(400, c.roots);
    try t.expectEqual(154, c.demands);
    try t.expectEqual(826, try c.radius());
    for (0..c.roots) |i| {
        const row = try c.neighbors(a, i);
        defer a.free(row);
        for (row) |e| {
            try t.expect(e.kind != .catalyst);
            const back = try c.neighbors(a, e.site);
            defer a.free(back);
            for (back) |twin| {
                if (twin.site == i and twin.kind == e.kind and twin.forward != e.forward) break;
            } else return error.Asymmetric;
        }
    }
}

fn testPair(terms: *std.ArrayList(Term), a: Allocator, map: Index, u: usize, target_site: usize, kind: Kind, number: usize) !void {
    if (map.get(target_site)) |v| try terms.append(a, .{ .u = u, .v = v, .kind = kind, .index = number });
}

pub const Ball = struct {
    /// Borrowed until the next Search.ball. The root is sites[0].
    sites: []const usize,
    terms: []const Term,
    layers: usize,
    m: usize,
    demands: usize,
    diagonal_cap: u128,
    radius: usize,

    pub fn bound(b: Ball, t: Term, x: []const f64) !f64 {
        if (x.len != b.demands) return error.InvalidShape;
        if (t.demand()) {
            if (t.index >= x.len) return error.InvalidIndex;
            if (x[t.index] < 0 or !math.isFinite(x[t.index])) return error.InvalidDistance;
            return x[t.index];
        }
        return switch (t.kind) {
            .radial => @floatFromInt(b.m),
            .diagonal => @floatFromInt(b.diagonal_cap),
            .cable, .join => 0,
            .tile, .probe => 1,
            .catalyst => @floatFromInt(2 * @as(u128, b.m)),
            else => unreachable,
        };
    }

    pub fn maxError(b: Ball, x: []const f64, metric: Metric) !f64 {
        if (x.len != b.demands) return error.InvalidShape;
        try metric.validate(b);
        var worst: f64 = 0;
        for (b.terms) |t| {
            const distance = try metric.distance(b, t.u, t.v);
            if (!math.isFinite(distance) or distance < 0) return error.InvalidDistance;
            const diff = distance - try b.bound(t, x);
            worst = @max(worst, if (t.equality()) @abs(diff) else diff);
        }
        return worst;
    }

    /// Upper estimate using the zero metric and a finite list of
    /// admissible metrics supplied for this ball format.
    pub fn estimate(b: Ball, x: []const f64, table: []const Metric) !Estimate {
        var best = Estimate{ .value = try b.maxError(x, .zero), .witness = null };
        for (table, 0..) |metric, i| {
            const y = try b.maxError(x, metric);
            if (y < best.value) best = .{ .value = y, .witness = i };
        }
        return best;
    }
};

pub const Search = struct {
    a: Allocator,
    map: Index,
    sites: std.ArrayList(usize) = .empty,
    terms: std.ArrayList(Term) = .empty,
    edges: List = .empty,

    pub fn init(a: Allocator) Search {
        return .{ .a = a, .map = Index.init(a) };
    }
    pub fn deinit(s: *Search) void {
        s.map.deinit();
        s.sites.deinit(s.a);
        s.terms.deinit(s.a);
        s.edges.deinit(s.a);
        s.* = undefined;
    }

    fn insert(s: *Search, site: usize) !void {
        const e = try s.map.getOrPut(site);
        if (e.found_existing) return;
        e.value_ptr.* = s.sites.items.len;
        try s.sites.append(s.a, site);
    }

    fn tests(s: *Search, c: Core, u: usize, site: usize, installed: ?Installed) !void {
        s.edges.clearRetainingCapacity();
        try c.edges(s.a, &s.edges, site);
        for (s.edges.items) |e| if (e.forward) try testPair(&s.terms, s.a, s.map, u, e.site, e.kind, 0);

        const layer = site % c.layers;
        if (layer != 0) {
            if (layer % 2 == 1) try testPair(&s.terms, s.a, s.map, u, site + 1, .catalyst, 0);
            return;
        }
        const col = site / c.layers;
        if (col < c.plan.n) {
            return testPair(&s.terms, s.a, s.map, u, try c.target(c.route.words[col].dst), .data, col);
        }
        if (col < 2 * c.plan.n or col % 2 != 0) return;
        const slot = (col - 2 * c.plan.n) / 2;
        if (c.incoming.get(slot)) |i| {
            const dst = try c.center(c.route.tiles[i].dst, .output);
            const start = c.plan.n + (c.layers - 1) * i;
            for (1..c.layers) |j| try testPair(&s.terms, s.a, s.map, u, dst + j, .signed, start + (j - 1));
        }
        if (installed) |z| if (z.links.get(slot)) |dst| {
            try testPair(&s.terms, s.a, s.map, u, try c.center(dst, .output), .probe, 0);
        };
    }

    /// The induced ball contains all and only constraints with both
    /// endpoints present. A tested link never changes the BFS frontier.
    pub fn ball(s: *Search, c: Core, root: usize, radius: usize, installed: ?Installed) !Ball {
        if (root >= c.roots) return error.InvalidIndex;
        s.map.clearRetainingCapacity();
        s.sites.clearRetainingCapacity();
        s.terms.clearRetainingCapacity();
        try s.insert(root);
        var head: usize = 0;
        var depth: usize = 0;
        while (head < s.sites.items.len and depth < radius) : (depth += 1) {
            const end = s.sites.items.len;
            while (head < end) : (head += 1) {
                s.edges.clearRetainingCapacity();
                try c.edges(s.a, &s.edges, s.sites.items[head]);
                for (s.edges.items) |e| try s.insert(e.site);
            }
        }
        for (s.sites.items, 0..) |site, u| try s.tests(c, u, site, installed);
        return .{ .sites = s.sites.items, .terms = s.terms.items, .layers = c.layers, .m = c.m, .demands = c.demands, .diagonal_cap = c.diagonal_cap, .radius = radius };
    }
};

pub const Estimate = struct { value: f64, witness: ?usize };

/// The admissibility of nonzero metric tables is a mathematical input.
/// Frame is the metric obtained by placing all columns at one point
/// in a k-flat. A dense table uses the ball's local vertex order.
pub const Metric = union(enum) {
    zero,
    frame,
    dense: @import("energy.zig").Metric,
    line: []const f64,

    fn validate(m: Metric, b: Ball) !void {
        switch (m) {
            .dense => |t| if (t.n != b.sites.len or t.data.len != try math.mul(usize, t.n, t.n)) return error.InvalidShape,
            .line => |t| {
                if (t.len != b.sites.len) return error.InvalidShape;
                for (t) |v| if (!math.isFinite(v)) return error.InvalidDistance;
            },
            else => {},
        }
    }

    pub fn distance(m: Metric, b: Ball, i: usize, j: usize) !f64 {
        if (i >= b.sites.len or j >= b.sites.len) return error.InvalidIndex;
        switch (m) {
            .zero => return 0,
            .dense => |t| return t.get(i, j),
            .line => |t| {
                if (t.len != b.sites.len) return error.InvalidShape;
                return @abs(t[i] - t[j]);
            },
            .frame => {
                const x = b.sites[i] % b.layers;
                const y = b.sites[j] % b.layers;
                const radius: f64 = @floatFromInt(b.m);
                if (x == y) return 0;
                if (x == 0 or y == 0) return radius;
                return if ((x - 1) / 2 == (y - 1) / 2) 2 * radius else @sqrt(@as(f64, 2)) * radius;
            },
        }
    }
};

pub const Uniform = struct {
    entries: []const Metric,
    pub fn table(u: Uniform, _: Ball) ![]const Metric {
        return u.entries;
    }
};

pub const Survey = struct {
    roots: usize,
    tested: usize,
    worst: f64,
    normalized: f64,
};

/// The provider supplies a table separately for each ball and can
/// reuse its buffer. The denominator is the number of words.
pub fn survey(a: Allocator, c: Core, x: []const f64, installed: ?Installed, provider: anytype) !Survey {
    if (x.len != c.demands) return error.InvalidShape;
    for (x, 0..) |v, i| {
        const bound: f64 = if (i < c.plan.n) @floatFromInt(c.plan.stages.len) else @floatFromInt(@as(u128, c.m) + 1);
        if (!(v >= 0 and v <= bound)) return error.OutsideBox;
    }
    const radius = try c.radius();
    var s = Search.init(a);
    defer s.deinit();
    var total: f64 = 0;
    var worst: f64 = 0;
    var tests: usize = 0;
    for (0..c.roots) |i| {
        const b = try s.ball(c, i, radius, installed);
        const e = try b.estimate(x, try provider.table(b));
        tests = try math.add(usize, tests, b.terms.len);
        worst = @max(worst, e.value);
        total += e.value;
    }
    if (!math.isFinite(total)) return error.Overflow;
    return .{ .roots = c.roots, .tested = tests, .worst = worst, .normalized = total / @as(f64, @floatFromInt(c.plan.n)) };
}

test "induced balls, separate signed demands, probes and frame estimates" {
    const t = std.testing;
    const a = t.allocator;
    var p = try Plan.init(a, 1, 1, .small);
    defer p.deinit(a);
    var r = try Route.init(a, p, &.{ 1, 0 });
    defer r.deinit(a);
    var c = try Core.init(a, p, r, .{}, 1, 10);
    defer c.deinit(a);
    var s = Search.init(a);
    defer s.deinit();
    var marks: [38]?usize = @splat(null);
    marks[0] = 0;
    marks[19] = 0;
    const packing = Packing{ .records = &.{ 0, 19 }, .length = 2 };
    var z = try Installed.init(a, p, r, .{}, packing, &marks);
    defer z.deinit();
    const from = try c.center(0, .input);
    const singleton = try s.ball(c, from, 0, z);
    try t.expectEqual(1, singleton.sites.len);
    try t.expectEqual(0, singleton.terms.len);
    const b1 = try s.ball(c, from, 1, null);
    const n = b1.sites.len;
    const m = b1.terms.len;
    const b2 = try s.ball(c, from, 1, z);
    try t.expectEqual(n, b2.sites.len);
    try t.expectEqual(m + 1, b2.terms.len);
    const b = try s.ball(c, from, try c.radius(), z);
    try t.expectEqual(c.roots, b.sites.len);
    var signed: usize = 0;
    var data: usize = 0;
    var catalysts: usize = 0;
    for (b.terms) |v| switch (v.kind) {
        .signed => signed += 1,
        .data => data += 1,
        .catalyst => catalysts += 1,
        else => {},
    };
    try t.expectEqual(76, signed);
    try t.expectEqual(2, data);
    try t.expectEqual(80, catalysts);
    var x: [78]f64 = @splat(10);
    x[0] = 0;
    x[1] = 0;
    const e = try b.estimate(&x, &.{.frame});
    try t.expectEqual(0, e.value);
    try t.expectEqual(0, e.witness.?);
    const table = Uniform{ .entries = &.{.frame} };
    try t.expectEqual(0, (try survey(a, c, &x, z, table)).normalized);
    x[4] = 10.25;
    try t.expectEqual(30, (try survey(a, c, &x, z, table)).normalized);
}
