//! Compile an actual §10.3 substep into ternary value tables. Each former
//! field is opened at both ends. Demand pins are independent local sums.
//! Shared selectors on absorbed edges are summed once at their common site.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const graph = @import("factor_graph.zig");
const energy = @import("energy.zig");
const slots = @import("slots.zig");
const shrink = @import("shrink.zig");
const reports = @import("shrink_reports.zig");
const motif = @import("motif.zig");
const tree = @import("task_tree.zig");
const truth = @import("task_truth.zig");
const six = energy.six;
const Slices = std.ArrayList(tree.Slice);

pub const Config = struct {
    bounds: shrink.Bounds,
    reports: reports.Limits,
    block: ?[]const usize = null,
    scale: usize = 1,
    exponent: i256 = 0,
    graph: graph.Limits = .{},
    maps: motif.LocalLimits = .{},
};

pub const Accounting = struct {
    /// Independent demand arguments for both ends of every original bit.
    halves: usize = 0,
    /// Absorbed supply bits, excluding determined selectors.
    internal: usize = 0,
    /// These local codes are uniquely determined by the histogram.
    fixed: usize = 0,
    /// Total physical width of the retained fields.
    shared: usize = 0,
    /// Maximum number of variables summed at one new position.
    peak: usize = 0,
};

pub const Stage = struct {
    /// Borrows the previous layout's widths. The value graph owns its
    /// rows, so it can be separated with takeGraph and used independently.
    step: reports.Step,
    output: graph.Graph,
    summed: []const usize,
    accounting: Accounting,

    pub fn deinit(s: *Stage) void {
        s.step.deinit();
        s.output.deinit();
        s.* = undefined;
    }

    /// Consume this stage while retaining its new value graph.
    pub fn takeGraph(s: *Stage) graph.Graph {
        const out = s.output;
        s.step.deinit();
        s.* = undefined;
        return out;
    }

    /// Product of the complete level ranges, including the highest
    /// possible carry of each local sum.
    pub fn levels(s: Stage) !usize {
        var result: usize = 1;
        for (s.summed) |n| result = try math.mul(usize, result, n + 1);
        return result;
    }
    pub fn digits(s: Stage, index: usize, out: []usize) !void {
        if (out.len != s.summed.len) return error.InvalidShape;
        var n = index;
        for (s.summed, out) |k, *p| {
            p.* = n % (k + 1);
            n /= k + 1;
        }
        if (n != 0) return error.InvalidIndex;
    }

    /// Exact contraction for a single open entry and the current choice
    /// of histogram and level at every position.
    pub fn contract(s: Stage, a: A, open: []const u1, max_work: u128) !@import("tasks.zig").Result {
        return s.output.view.contract(a, open, max_work);
    }
};

fn append(mem: A, list: *Slices, s: tree.Slice) !void {
    if (s.count == 0) return;
    if (list.items.len != 0) {
        const last = &list.items[list.items.len - 1];
        if (last.source == s.source and last.shift == 0 and s.shift == 0 and last.first + last.count == s.first) {
            last.count += s.count;
            return;
        }
    }
    try list.append(mem, s);
}

const Point = struct {
    builder: truth.Builder,
    children: std.ArrayList(tree.Child) = .empty,
    open: std.ArrayList(usize) = .empty,
    inputs: usize = 0,
    summed: usize = 0,

    fn take(p: *Point, n: usize) !tree.Slice {
        const first = p.summed;
        p.summed = try math.add(usize, first, n);
        if (p.summed >= @bitSizeOf(usize)) return error.TooManyBoundBits;
        return .{ .source = .bound, .first = first, .count = n };
    }
    fn argument(p: *Point, n: usize) !tree.Slice {
        const first = p.inputs;
        p.inputs = try math.add(usize, first, n);
        return .{ .source = .argument, .first = first, .count = n };
    }

    fn child(p: *Point, root: usize, fields: []const tree.Slice) !void {
        try p.children.append(p.builder.mem, .{ .root = root, .fields = fields });
    }

    fn finish(p: *Point, level: usize) !tree.Tree {
        if (p.children.items.len == 0) {
            if (p.summed != 0 or p.inputs != 0) return error.MissingValue;
            _ = try p.builder.leaf(.{ .legs = 0, .data = if (level == 0) &.{1} else &.{0} });
        } else _ = try p.builder.join(p.inputs, .{ .summed = p.summed, .level = level, .children = p.children.items });
        return p.builder.finish();
    }
};

const Cell = struct {
    occurrence: motif.Occurrence,
    place: [6]usize,
    demand: [4]tree.Slice,
    supply: [8][2]tree.Slice,
    opts: motif.Options,
};

fn position(x: slots.Vertex, lanes: usize) usize {
    return x.base * lanes + x.lane;
}

pub fn locations(step: reports.Step, i: usize) ![6]usize {
    const p = step.input.packing;
    const s = p.shape;
    const q = i / s.Q;
    const bundle = slots.Bundle{ .arc = q / s.residual / s.tags, .tag = (q / s.residual) % s.tags, .g = q % s.residual };
    const r = try p.roles(bundle, i % s.Q, step.decision.placement);
    const v = [_]slots.Vertex{ r.a, r.b, r.d };
    const choice = six.Placement{ .choice = if (step.decision.placement == .first) 1 else 2, .retained = step.wiring.accounting.kept, .local = step.wiring.accounting.local };
    var out: [6]usize = undefined;
    for (&out, 0..) |*x, k| x.* = position(v[try choice.image(k)], s.residual);
    return out;
}

const Work = struct {
    mem: A,
    store: A,
    points: []Point,
    entries: []?*Cell,
    acc: Accounting = .{},
    fields: std.ArrayList(graph.Field) = .empty,
    limits: graph.Limits,

    fn install(w: *Work, step: reports.Step, b: motif.Book, settings: reports.Settings, options: motif.LocalLimits) !void {
        for (step.records, step.input.widths, settings.counts, w.entries, 0..) |record, v, counts, *slot, i| {
            const index = record.menu_index orelse {
                slot.* = null;
                continue;
            };
            const cell = try w.mem.create(Cell);
            slot.* = cell;
            cell.place = try locations(step, i);
            cell.occurrence = try motif.Occurrence.init(w.mem, b, index, v, counts, options);
            cell.opts = .{};
            cell.supply = @splat(@splat(.{ .source = .zero, .count = 0 }));
            const o = cell.occurrence;
            if (!std.meta.eql(o.widths, step.rows[i].supply) or record.selector != o.selector or record.exponent != o.exponent) return error.FieldMismatch;
            for (&cell.demand, 0..) |*slice, role| {
                const n = v[role / 2];
                slice.* = try w.points[cell.place[role]].take(n);
                w.acc.halves = try math.add(usize, w.acc.halves, n);
            }
            for (six.supply, o.widths, 0..) |edge, width, k| {
                const src = cell.place[edge.u];
                const dst = cell.place[edge.v];
                if (src != dst) continue;
                const fixed = if (o.orders.len == 1) o.selector else 0;
                cell.opts.fixed[k] = fixed != 0;
                const tied = try w.points[src].take(width - fixed);
                cell.supply[k] = .{ tied, tied };
                w.acc.fixed = try math.add(usize, w.acc.fixed, fixed);
                w.acc.internal = try math.add(usize, w.acc.internal, width - fixed);
            }
        }
    }

    fn inherited(w: *Work, step: reports.Step, old: graph.View) !void {
        const p = step.input.packing;
        const s = p.shape;
        const image = try w.mem.alloc(usize, old.sites.len);
        const fields = try w.mem.alloc(Slices, old.sites.len);
        @memset(fields, .empty);
        for (old.sites, image, fields, 0..) |site, *where, *fs, i| {
            const x = slots.Vertex{ .base = i / old.lanes, .lane = i % old.lanes };
            where.* = position(try p.image(x, step.decision.placement), s.residual);
            const pt = &w.points[where.*];
            try append(w.mem, fs, try pt.argument(site.open.len));
            try pt.open.appendSlice(w.store, site.open);
        }
        if (w.acc.halves != try math.mul(usize, old.shared, 2)) return error.WidthMismatch;
        for (old.wires) |wire| {
            const f = wire.field;
            const id = slots.Wire{ .arc = f.arc, .lane = f.from % old.lanes };
            const rev = (try p.locate(id)).reverse;
            for (0..f.width) |i| {
                const d = try step.input.toDemand(.{ .wire = id, .bit = i });
                const c = w.entries[d.occurrence] orelse return error.MissingValue;
                const roles: [2]usize = if (d.ab) .{ 0, 1 } else if (rev) .{ 3, 2 } else .{ 2, 3 };
                for (roles, [_]usize{ f.from, f.to }) |role, j| {
                    if (image[j] != c.place[role] or d.bit >= c.demand[role].count) return error.BadPlacement;
                    try append(w.mem, &fields[j], .{ .source = .bound, .first = c.demand[role].first + d.bit });
                }
            }
        }
        for (old.sites, image, fields) |s0, id, fs| {
            const p0 = &w.points[id];
            const src = old.recipes[s0.recipe];
            // A unit scalar has no open arguments or incident fields.
            if (src.inputs == 0 and src.tree.nodes.len == 1 and src.tree.nodes[0].body == .leaf and std.mem.allEqual(i8, src.tree.nodes[0].body.leaf.data, 1)) continue;
            try p0.child(try p0.builder.append(src), fs.items);
        }
    }

    fn retain(w: *Work, wire: shrink.Wiring) !void {
        // Assign the whole field once before materializing its nonempty
        // parallel parts. Source and destination agree on bit order.
        for (wire.runs, 0..) |run, id| {
            const start = run.occurrence orelse continue;
            const k = run.kind;
            const edge = six.supply[k];
            var parts: usize = 0;
            for (0..wire.lanes) |lane| {
                const occ = start + (lane ^ run.source_shift) * wire.stride;
                const cell = w.entries[occ] orelse continue;
                const width = cell.occurrence.widths[k];
                const src = run.from * wire.lanes + lane;
                const dst = run.to * wire.lanes + (lane ^ run.shift);
                if (cell.place[edge.u] != src or cell.place[edge.v] != dst) return error.BadPlacement;
                if (width > w.limits.shared - w.acc.shared) return error.TrafficLimit;
                w.acc.shared += width;
                cell.supply[k] = .{ try w.points[src].argument(width), try w.points[dst].argument(width) };
                parts = @max(parts, @min(width, run.count));
            }
            for (0..parts) |part| for (0..wire.lanes) |lane| {
                const width = try wire.width(id, part, lane);
                if (width == 0) continue;
                try w.fields.append(w.mem, .{ .arc = run.global + part, .from = run.from * wire.lanes + lane, .to = run.to * wire.lanes + (lane ^ run.shift), .width = width });
            };
        }
    }

    fn render(w: *Work) !void {
        for (w.entries) |maybe| {
            const c = maybe orelse continue;
            for (c.place, 0..) |id, role| {
                const point = &w.points[id];
                var fields: Slices = .empty;
                if (role < 4) try append(w.mem, &fields, c.demand[role]);
                for (six.supply, c.supply, 0..) |edge, sides, k| {
                    if (edge.u != role and edge.v != role) continue;
                    const field = sides[@intFromBool(edge.v == role)];
                    const hidden = if (c.opts.fixed[k]) c.occurrence.selector else 0;
                    if (field.count + hidden != c.occurrence.widths[k]) return error.WidthMismatch;
                    try append(w.mem, &fields, field);
                }
                const root = try c.occurrence.append(&point.builder, role, c.opts);
                try point.child(root, fields.items);
            }
        }
    }

    fn finish(w: *Work, step: reports.Step, settings: reports.Settings, store: graph.Store) !Stage {
        const sites = try w.store.alloc(graph.Site, w.points.len);
        const recipes = try w.store.alloc(tree.Prepared, w.points.len);
        const summed = try w.store.alloc(usize, w.points.len);
        var left = w.limits.nodes;
        for (w.points, sites, recipes, summed, settings.levels, 0..) |*p, *site, *out, *n, level, i| {
            n.* = p.summed;
            w.acc.peak = @max(w.acc.peak, p.summed);
            const table = try p.finish(level);
            if (table.nodes.len > left) return error.NodeLimit;
            left -= table.nodes.len;
            out.* = try table.prepare(w.store, w.limits.lookup);
            site.* = .{ .recipe = i, .open = p.open.items };
        }
        const net = try graph.assemble(w.store, step.wiring.sites, step.wiring.lanes, step.wiring.degree, sites, recipes, w.fields.items, w.limits);
        if (net.shared != w.acc.shared) return error.WidthMismatch;
        var squares: u256 = 0;
        for (net.wires) |wire| squares += @as(u256, wire.field.width) * wire.field.width;
        if (try math.mul(u256, squares, try math.mul(usize, net.sites.len, net.degree)) != step.wiring.accounting.new_y2) return error.EnergyMismatch;
        var supply: u256 = 0;
        for (step.decision.totals.widths) |n| supply += n;
        if (supply != @as(u256, w.acc.shared) + w.acc.fixed + w.acc.internal) return error.WidthMismatch;
        return .{ .step = step, .output = .{ .store = store, .view = net }, .summed = summed, .accounting = w.acc };
    }
};

pub fn compile(a: A, old: energy.Layout, source: graph.View, b: motif.Book, settings: reports.Settings, cfg: Config) !Stage {
    try source.validate(a, cfg.graph);
    try source.matches(a, old);
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    const arcs = try scratch.alloc(slots.Arc, old.arcs.len);
    for (old.arcs, arcs) |edge, *arc| arc.* = .{ .from = edge.from, .to = edge.to, .shift = edge.shift };
    const h = reports.Header{ .graph = .{ .bases = old.bases, .lanes = old.lanes, .arcs = arcs }, .menu = b.menu, .block = cfg.block, .bounds = cfg.bounds, .scale = cfg.scale, .exponent = cfg.exponent, .limits = cfg.reports };
    var step = try reports.Step.compile(a, h, old, settings);
    errdefer step.deinit();
    const n = try math.mul(usize, step.wiring.sites, step.wiring.lanes);
    if (n > cfg.graph.positions) return error.PositionLimit;
    var store = try graph.Store.init(a);
    errdefer store.deinit();
    var w = Work{ .mem = scratch, .store = store.mem(), .points = try scratch.alloc(Point, n), .entries = try scratch.alloc(?*Cell, step.records.len), .limits = cfg.graph };
    @memset(w.points, .{ .builder = .{ .mem = w.store, .max_nodes = @min(cfg.graph.nodes, cfg.graph.lookup.key_bits) } });
    try w.install(step, b, settings, cfg.maps);
    try w.inherited(step, source);
    try w.retain(step.wiring);
    try w.render();
    return w.finish(step, settings, store);
}

const example_config = Config{
    .bounds = .{ .m = 2, .j = @import("algebra.zig").Rational.init(63, 32) catch unreachable, .c = @import("algebra.zig").Rational.int(100) },
    .reports = .{ .fields = 1 << 18, .high = 32, .low = 32, .population = 64, .levels = 64, .exponent = 1000 },
};

fn trial(a: A, ab: bool, rev: bool, via: motif.Via, scale: usize) !void {
    const n = try slots.Shape.minimum(2) * 2;
    const empty = try a.alloc(usize, n);
    defer a.free(empty);
    @memset(empty, 0);
    const w = try a.dupe(usize, empty);
    defer a.free(w);
    var arcs: [4]energy.Arc = undefined;
    for (&arcs, 0..) |*arc, i| arc.* = .{ .from = i / 2, .to = (i / 2) ^ 1, .shift = 13 * i + 1, .widths = empty };
    const g = energy.Layout{ .bases = 2, .lanes = n, .arcs = &arcs };
    var pack = try slots.Plan.init(a, g);
    defer pack.deinit();
    const piece = slots.Piece{ .bundle = .{ .arc = 0, .tag = 7, .g = 1 }, .kind = if (ab) .ab else .cd, .index = if (rev) pack.shape.K / 2 else 0, .reverse = rev };
    const src = try pack.wire(piece);
    w[src.lane] = 1;
    arcs[src.arc].widths = w;
    const arc = arcs[src.arc];
    const ids = try a.alloc(usize, 2 * n);
    defer a.free(ids);
    @memset(ids, 0);
    ids[arc.from * n + src.lane] = 1;
    ids[arc.to * n + (src.lane ^ arc.shift)] = 2;
    var unit = try truth.compile(a, 0, &.{1}, example_config.graph.lookup);
    defer unit.deinit();
    var f = try truth.compile(a, 1, &.{ 1, -1 }, example_config.graph.lookup);
    defer f.deinit();
    var z = try truth.compile(a, 1, &.{ 0, 1 }, example_config.graph.lookup);
    defer z.deinit();
    var old = try graph.fromLayout(a, g, .{ .legs = &.{ 0, 0 }, .sites = ids, .recipes = &.{ unit.prepared, f.prepared, z.prepared } }, example_config.graph);
    defer old.deinit();
    try t.expectEqual(-1, (try old.view.contract(a, &.{}, 1 << 24)).value);
    var p = try shrink.Input.init(a, g, 4 * n);
    defer p.deinit();
    var b = try motif.automatic(a, p, 2, 1, via, .{});
    defer b.deinit();
    const counts = try a.alloc([]const usize, p.widths.len);
    defer a.free(counts);
    for (p.widths, counts) |v, *x| x.* = if (v[0] + v[1] == 0) &.{} else &.{1};
    const levels = try a.alloc(usize, n * 2 / pack.shape.K);
    defer a.free(levels);
    @memset(levels, 0);
    var cfg = example_config;
    cfg.scale = scale;
    const settings = reports.Settings{ .counts = counts, .levels = levels };
    var stage = try compile(a, g, old.view, b, settings, cfg);
    defer stage.deinit();
    // Even an empty field carries two endpoint positions. Inherited
    // cuts and the source factors must follow exactly the same map.
    const boundary = @import("factor_boundary.zig");
    const endpoints = [_]boundary.Field{
        .{ .from = arc.from * n + src.lane, .to = arc.to * n + (src.lane ^ arc.shift), .width = 0 },
    };
    const prior = try boundary.Boundary.init(0, &.{.{ .fields = &endpoints, .padding = 2 }}, .{});
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const moved = try prior.through(scratch.allocator(), stage.step, .{});
    try moved.validate(a, stage.output.view);
    try t.expectEqual(2, moved.traffic);
    const fwd = try pack.image(.{ .base = arc.from, .lane = src.lane }, stage.step.decision.placement);
    try t.expectEqual(fwd.base * pack.shape.residual + fwd.lane, moved.packets[0].fields[0].from);
    const acc = stage.accounting;
    try t.expectEqual(2, acc.halves);
    try t.expectEqual(8, acc.fixed);
    try t.expectEqual(2, acc.internal);
    try t.expectEqual(10, acc.shared);
    try t.expectEqual(if (via == .m or ab) slots.Choice.first else .second, stage.step.decision.placement);
    const v = stage.output.view;
    try v.validate(a, cfg.graph);
    try t.expectEqual(10, v.wires.len);
    var trace = try @import("factor_trace.zig").issue(a, old.view, stage, v, b, settings, cfg);
    defer trace.deinit();
    try t.expectEqual(8, trace.children);
    try t.expectEqual(22, trace.index.len);
    try t.expectEqual(14, trace.origin.len);
    var formal: [22]u1 = undefined;
    var input: [14]u1 = undefined;
    var back: [14]u1 = undefined;
    for (0..1 << 14) |x| {
        for (&input, 0..) |*bit, j| bit.* = @truncate(x >> @intCast(j));
        try trace.push(&input, &formal);
        try trace.pull(&formal, &back);
        try t.expectEqualSlices(u1, &input, &back);
    }
    for (trace.index, 0..) |maybe, i| if (maybe == null) {
        formal[i] ^= 1;
        try t.expectError(error.InconsistentSelector, trace.pull(&formal, &back));
        break;
    };
    const r = try stage.contract(a, &.{}, 1 << 32);
    try t.expectEqual(-1, r.value);
    try t.expectEqual(1, r.surviving);
    const m = try stage.levels();
    try stage.digits(m - 1, levels);
    try t.expectEqualSlices(usize, stage.summed, levels);
    try t.expectError(error.InvalidIndex, stage.digits(m, levels));
    try stage.digits(1, levels);
    var upper = try compile(a, g, old.view, b, settings, cfg);
    defer upper.deinit();
    try t.expectEqual(0, (try upper.contract(a, &.{}, 1 << 32)).value);
}

test "six-point value routing through AB, CD, reverse CD, both placements and extra slot scaling" {
    try trial(t.allocator, true, false, .m, 1);
    try trial(t.allocator, false, false, .m, 2);
    try trial(t.allocator, false, true, .n, 1);
}
