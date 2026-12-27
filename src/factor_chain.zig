//! Bounded composition of Section 10 graph changes, with all terminal
//! alternatives lowered to independent Section 11 RAM images.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const graph = @import("factor_graph.zig");
const edges = @import("factor_boundary.zig");
const lift = @import("factor_lift.zig");
const pad = @import("factor_pad.zig");
const terminal = @import("factor_tasks.zig");
const batch = @import("factor_batch.zig");
const family = @import("factor_family.zig");
const fusion = @import("factor_fusion.zig");
const motif = @import("motif.zig");
const shrink = @import("shrink.zig");
const Layout = @import("energy.zig").Layout;
const truth = @import("task_truth.zig");
const Sum = @import("wide.zig").Sum;
const t = std.testing;

pub const Input = struct {
    view: graph.View,
    layout: Layout,
    exponent: i256 = 0,
};

pub const Substitution = struct {
    bounds: shrink.Bounds,
    reports: @import("shrink_reports.zig").Limits,
    /// An omitted catalog asks for the routed identity on every
    /// occupied rounded demand, using the indicated denominator.
    book: ?motif.Book = null,
    via: motif.Via = .m,
    denominator: usize = 1,
    scale: usize = 1,
    /// Add empty sites with unit factors up to the slot minimum.
    extend: bool = false,
    maps: motif.LocalLimits = .{},
    catalog: motif.Limits = .{},
};

pub const Action = union(enum) {
    /// Rebuild a minimal regular layout from occupied arc numbers.
    normalize,
    /// Discard entirely idle bases before restoring a small degree.
    compact,
    /// Restrict shared bits forced by the support of an endpoint.
    freeze,
    degree: @import("restore.zig").Options,
    regroup: struct { overhead: usize = 0, parameters: @import("lanes.zig").Parameters, options: @import("repack.zig").Options = .{} },
    substitute: Substitution,
};

pub const Limits = struct {
    graph: graph.Limits = .{},
    cuts: edges.Limits = .{},
    normalize: pad.Options = .{},
    family: family.Limits = .{},
    terminal: terminal.Config = .{},
    ram: @import("island_ram.zig").Limits = .{},
    /// Cumulative limits include all retained and discarded branches.
    generated: usize = 4096,
    positions: usize = 1 << 23,
    /// Reissue each histogram and digit combination and verify slices.
    readback: bool = false,
    freeze_work: u128 = 1 << 24,
};

pub const Stats = struct {
    generated: usize = 0,
    positions: usize = 0,
    added_units: usize = 0,
    removed_units: usize = 0,
    frozen_bits: usize = 0,
    freeze_work: u128 = 0,
    expansions: usize = 0,
    relay_bits: usize = 0,
    kept: usize = 0,
    discarded: usize = 0,
    peak_traffic: usize = 0,
};

pub const Replay = struct {
    kept: terminal.Result,
    discarded: terminal.Result,
    pub fn deinit(r: *Replay) void {
        r.kept.deinit();
        r.discarded.deinit();
        r.* = undefined;
    }
};

pub const Output = struct {
    stats: Stats,
    kept: batch.Batch,
    discarded: batch.Batch,
    pub fn deinit(o: *Output) void {
        o.kept.deinit();
        o.discarded.deinit();
        o.* = undefined;
    }

    /// Compare the two independently executable programs to the source
    /// at one external assignment. Both sides use the same work budget.
    pub fn replay(o: Output, a: A, input: Input, open: []const u1, limit: u128) !Replay {
        const v = try input.view.contract(a, open, limit);
        var k = try o.kept.contract(a, open, limit - v.work);
        errdefer k.deinit();
        var d = try o.discarded.contract(a, open, limit - v.work - k.work);
        errdefer d.deinit();
        var original = try Sum.fromInt(a, v.value);
        defer original.deinit(a);
        var target = try original.shifted(a, math.cast(i128, input.exponent) orelse return error.Exponent, false);
        defer target.deinit(a);
        try target.append(a, d.value, true);
        if (!try target.eql(a, k.value)) return error.IncorrectIdentity;
        return .{ .kept = k, .discarded = d };
    }
};

const Piece = struct {
    view: graph.View,
    layout: ?Layout,
    cuts: edges.Boundary,
    exponent: i256,
    fn item(p: Piece) terminal.Item {
        return .{ .view = p.view, .exponent = p.exponent, .cuts = p.cuts };
    }
};

/// Each resource has its own allocator. Release in reverse construction
/// order so a stage can borrow its predecessor's layout and trees.
const Resource = union(enum) {
    regular: pad.Regular,
    lifted: lift.Output,
    generated: family.Family,
    automatic: motif.Book,
    fn deinit(r: *Resource) void {
        switch (r.*) {
            inline else => |*obj| obj.deinit(),
        }
    }
};

const Build = struct {
    a: A,
    mem: A,
    cap: Limits,
    stats: Stats = .{},
    owned: std.ArrayList(Resource) = .empty,
    dropped: std.ArrayList(terminal.Item) = .empty,
    fn own(b: *Build, resource: Resource) !void {
        var r = resource;
        errdefer r.deinit();
        try b.owned.append(b.a, r);
    }
    fn deinit(b: *Build) void {
        while (b.owned.pop()) |v| {
            var r = v;
            r.deinit();
        }
        b.owned.deinit(b.a);
        b.dropped.deinit(b.a);
    }
    fn charge(b: *Build, count: usize) !void {
        if (count > b.cap.positions - b.stats.positions) return error.PositionLimit;
        b.stats.positions += count;
    }
    fn emit(b: *Build, q: Piece, keep: bool, out: *std.ArrayList(Piece)) !void {
        if (b.stats.generated >= b.cap.generated) return error.SettingLimit;
        b.stats.generated += 1;
        try b.charge(q.view.sites.len);
        try q.cuts.validate(b.a, q.view);
        b.stats.peak_traffic = @max(b.stats.peak_traffic, try math.add(usize, q.view.shared, q.cuts.traffic));
        if (keep) try out.append(b.a, q) else try b.dropped.append(b.a, q.item());
    }
    fn regular(b: *Build, x: Piece) !Piece {
        if (x.layout != null) return x;
        var opts = b.cap.normalize;
        opts.graph = b.cap.graph;
        const r = try pad.regularize(b.a, x.view, opts);
        try b.own(.{ .regular = r });
        return .{ .view = r.view, .layout = r.layout, .cuts = x.cuts, .exponent = x.exponent };
    }

    fn compact(b: *Build, x: Piece) !Piece {
        const g = x.view;
        const used = try b.a.alloc(bool, g.bases);
        defer b.a.free(used);
        @memset(used, false);
        for (g.sites, 0..) |s, i| {
            const r = g.recipes[s.recipe];
            if (r.inputs != 0 or r.tree.nodes.len != 1 or r.tree.nodes[0].body != .leaf or !std.mem.allEqual(i8, r.tree.nodes[0].body.leaf.data, 1))
                used[i / g.lanes] = true;
        }
        // A width-zero cut also contributes to task ownership.
        for (x.cuts.packets) |q| for (q.fields) |f| {
            used[f.from / g.lanes] = true;
            used[f.to / g.lanes] = true;
        };
        var count = std.mem.countScalar(bool, used, true);
        for (used) |*u| {
            if (count >= 2) break;
            if (!u.*) {
                u.* = true;
                count += 1;
            }
        }
        const sites = try b.mem.alloc(graph.Site, count * g.lanes);
        const host = try b.a.alloc(usize, g.sites.len);
        defer b.a.free(host);
        @memset(host, sites.len);
        var next: usize = 0;
        for (g.sites, 0..) |s, i| if (used[i / g.lanes]) {
            host[i] = next;
            sites[next] = s;
            next += 1;
        };
        b.stats.removed_units = try math.add(usize, b.stats.removed_units, g.sites.len - sites.len);
        const fields = try b.mem.alloc(graph.Field, g.wires.len);
        var arc: usize = 0;
        for (g.wires, fields, 0..) |w, *f, i| {
            if (i != 0 and g.wires[i - 1].field.arc != w.field.arc) arc += 1;
            f.* = .{ .arc = arc, .from = host[w.field.from], .to = host[w.field.to], .width = w.field.width };
        }
        const view = try graph.assemble(b.mem, count, g.lanes, g.degree, sites, g.recipes, fields, b.cap.graph);
        const cuts = try x.cuts.move(b.mem, host, &.{}, b.cap.cuts);
        return b.regular(.{ .view = view, .layout = null, .cuts = cuts, .exponent = x.exponent });
    }
    fn extend(b: *Build, x: Piece, fields: usize) !Piece {
        const old = x.layout.?;
        const g = x.view;
        const n = try @import("slots.zig").Shape.minimum(g.degree);
        if (g.lanes >= n) return x;
        const count = try math.mul(usize, g.bases, n);
        if (count > b.cap.graph.positions) return error.PositionLimit;
        if (old.arcs.len > fields / n) return error.FieldLimit;
        const added = count - g.sites.len;
        try b.charge(added);
        b.stats.added_units += added;
        const mem = b.mem;
        const arcs = try mem.dupe(@import("energy.zig").Arc, old.arcs);
        const zero = try mem.alloc(usize, n);
        @memset(zero, 0);
        for (arcs) |*e| {
            if (std.mem.allEqual(usize, e.widths, 0)) {
                e.widths = zero;
            } else {
                const width = try mem.dupe(usize, zero);
                @memcpy(width[0..g.lanes], e.widths);
                e.widths = width;
            }
        }
        const l = Layout{ .bases = g.bases, .lanes = n, .arcs = arcs };
        const sites = try mem.alloc(graph.Site, count);
        @memset(sites, .{ .open = &.{}, .recipe = g.recipes.len });
        const host = try mem.alloc(usize, g.sites.len);
        for (g.sites, 0..) |s, i| {
            const pos = i / g.lanes * n + i % g.lanes;
            host[i] = pos;
            sites[pos] = s;
        }
        const recipes = try mem.alloc(@import("task_tree.zig").Prepared, g.recipes.len + 1);
        @memcpy(recipes[0..g.recipes.len], g.recipes);
        var unit = truth.Builder{ .mem = mem };
        _ = try unit.leaf(.{ .legs = 0, .data = &.{1} });
        recipes[g.recipes.len] = try (try unit.finish()).prepare(mem, b.cap.graph.lookup);
        const active = try mem.alloc(graph.Field, g.wires.len);
        for (active, g.wires) |*v, w| {
            v.* = w.field;
            v.from = host[v.from];
            v.to = host[v.to];
        }
        const view = try graph.assemble(mem, g.bases, n, g.degree, sites, recipes, active, b.cap.graph);
        try view.matches(b.a, l);
        const cuts = try x.cuts.move(mem, host, &.{}, b.cap.cuts);
        try cuts.validate(b.a, view);
        return .{ .view = view, .layout = l, .cuts = cuts, .exponent = x.exponent };
    }
    fn expand(b: *Build, input: Piece, u: Substitution, out: *std.ArrayList(Piece)) !void {
        const x = if (u.extend) try b.extend(input, u.reports.fields) else input;
        const l = x.layout.?;
        const cfg = fusion.Config{ .bounds = u.bounds, .reports = u.reports, .scale = u.scale, .exponent = x.exponent, .graph = b.cap.graph, .maps = u.maps };
        const book = u.book orelse blk: {
            var plan = try shrink.Input.init(b.a, l, u.reports.fields);
            defer plan.deinit();
            const m = try motif.automatic(b.a, plan, u.bounds.m, u.denominator, u.via, u.catalog);
            try b.own(.{ .automatic = m });
            break :blk m;
        };
        var lim = b.cap.family;
        lim.terms = @min(lim.terms, b.cap.generated - b.stats.generated);
        lim.positions = @min(lim.positions, b.cap.positions - b.stats.positions);
        const f = try family.generate(b.a, l, x.view, book, cfg, lim);
        try b.own(.{ .generated = f });
        b.stats.expansions += 1;
        for (f.groups) |group| {
            const moved = try x.cuts.through(b.mem, group.stage.step, b.cap.cuts);
            for (f.terms[group.first..group.end], group.first..) |term, i| {
                if (b.cap.readback) try f.check(b.a, i, l, x.view, book, cfg);
                try b.emit(.{ .view = term.view, .layout = null, .exponent = term.exponent, .cuts = moved }, term.keep, out);
            }
        }
    }
    fn apply(b: *Build, input: Piece, op: Action, out: *std.ArrayList(Piece)) !void {
        if (b.stats.generated >= b.cap.generated) return error.SettingLimit;
        if (op == .freeze) {
            var room = b.cap.freeze_work - b.stats.freeze_work;
            const g = try @import("factor_freeze.zig").round(b.a, b.mem, input.view, b.cap.graph, &room);
            b.stats.freeze_work = b.cap.freeze_work - room;
            b.stats.frozen_bits = try math.add(usize, b.stats.frozen_bits, input.view.shared - g.shared);
            var q = input;
            if (g.shared != input.view.shared) {
                q.view = g;
                q.layout = null;
            }
            return b.emit(q, true, out);
        }
        if (op == .compact) return b.emit(try b.compact(input), true, out);
        if (op == .normalize) {
            var q = input;
            q.layout = null;
            return b.emit(try b.regular(q), true, out);
        }
        const x = try b.regular(input);
        const cfg = lift.Config{ .prior = x.cuts, .graph = b.cap.graph, .cuts = b.cap.cuts };
        const r = switch (op) {
            .compact, .normalize, .freeze => unreachable,
            .substitute => |u| return b.expand(x, u, out),
            .degree => |opts| try lift.restoreDegree(b.a, x.layout.?, x.view, opts, cfg),
            .regroup => |u| try lift.regroup(b.a, x.layout.?, x.view, u.overhead, u.parameters, u.options, cfg),
        };
        try b.own(.{ .lifted = r });
        b.stats.relay_bits = try math.add(usize, b.stats.relay_bits, r.relays);
        try b.emit(.{ .view = r.view, .layout = r.layout, .cuts = r.boundary, .exponent = x.exponent }, true, out);
    }
    fn compileBatch(b: *Build, items: []const terminal.Item, pins: usize) !batch.Batch {
        var cfg = b.cap.terminal;
        if (cfg.pins != null and cfg.pins.? != pins) return error.PinMismatch;
        cfg.pins = pins;
        cfg.graph = b.cap.graph;
        var table = try terminal.compile(b.a, items, cfg);
        defer table.deinit();
        var result = try batch.compile(b.a, table, b.cap.ram);
        errdefer result.deinit();
        try result.verify(b.a, table, b.cap.ram);
        return result;
    }
};

pub fn compile(a: A, input: Input, actions: []const Action, limits: Limits) !Output {
    try input.view.validate(a, limits.graph);
    try input.view.matches(a, input.layout);
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var b = Build{ .a = a, .mem = arena.allocator(), .cap = limits };
    defer b.deinit();
    var curr: std.ArrayList(Piece) = .empty;
    defer curr.deinit(a);
    var next: std.ArrayList(Piece) = .empty;
    defer next.deinit(a);
    const pins = input.view.open;
    try b.emit(.{ .view = input.view, .layout = input.layout, .cuts = .{ .pins = pins }, .exponent = input.exponent }, true, &curr);
    for (actions) |op| {
        next.clearRetainingCapacity();
        for (curr.items) |x| try b.apply(x, op, &next);
        std.mem.swap(std.ArrayList(Piece), &curr, &next);
    }
    const final = try a.alloc(terminal.Item, curr.items.len);
    defer a.free(final);
    for (curr.items, final) |x, *dst| dst.* = x.item();
    var keep = try b.compileBatch(final, pins);
    errdefer keep.deinit();
    const discarded = try b.compileBatch(b.dropped.items, pins);
    b.stats.kept = final.len;
    b.stats.discarded = b.dropped.items.len;
    return .{ .stats = b.stats, .kept = keep, .discarded = discarded };
}

const Q = @import("algebra.zig").Rational;
const auto = Substitution{
    .extend = true,
    .bounds = .{ .m = 1, .j = Q.init(63, 32) catch unreachable, .c = Q.int(300) },
    .reports = .{ .fields = 1 << 18, .high = 32, .low = 32, .population = 64, .levels = 64, .exponent = 1000 },
};

test "automatic graph substitution and RAM preserve nonuniform scalar signs" {
    const a = t.allocator;
    const l = Layout{ .bases = 2, .lanes = 2, .arcs = &.{
        .{ .from = 0, .to = 1, .shift = 1, .widths = &.{ 1, 0 } },
        .{ .from = 0, .to = 1, .shift = 0, .widths = &.{ 0, 0 } },
        .{ .from = 1, .to = 0, .shift = 0, .widths = &.{ 0, 0 } },
        .{ .from = 1, .to = 0, .shift = 0, .widths = &.{ 0, 0 } },
    } };
    const lim = (graph.Limits{}).lookup;
    var one = try truth.compile(a, 0, &.{1}, lim);
    defer one.deinit();
    var choose = try truth.compile(a, 1, &.{ 0, 1 }, lim);
    defer choose.deinit();
    var accept = try truth.compile(a, 1, &.{ 1, 1 }, lim);
    defer accept.deinit();
    const tree = @import("task_tree.zig");
    const literal = try tree.Tree.fromLeaf(.{ .legs = 0, .copies = 2, .uniform = false, .data = &.{ 1, -1 } });
    var neg = try (tree.Tree{ .nodes = &.{literal} }).prepare(a, lim);
    defer neg.deinit();
    var g = try graph.fromLayout(a, l, .{ .legs = &.{ 0, 0 }, .sites = &.{ 1, 3, 0, 2 }, .recipes = &.{ one.prepared, choose.prepared, accept.prepared, neg } }, .{});
    defer g.deinit();
    const input = Input{ .layout = l, .view = g.view, .exponent = -9 };
    const ops = [_]Action{.{ .substitute = auto }};
    try t.expectError(error.PositionLimit, compile(a, input, &ops, .{ .positions = 512 }));
    try t.expectError(error.TermLimit, compile(a, input, &ops, .{ .generated = 2 }));
    var result = try compile(a, input, &ops, .{ .readback = true });
    defer result.deinit();
    try t.expectEqual(8192 - 4, result.stats.added_units);
    try t.expectEqual(0, result.stats.discarded);
    try t.expectEqual(1, result.stats.expansions);
    var r = try result.replay(a, input, &.{}, 1 << 38);
    defer r.deinit();
    try t.expectEqual(-1, r.kept.value.signum());
    try t.expectEqual(-9, r.kept.value.logFloor().?);
    try t.expectEqual(0, r.discarded.paths);
}

const source = @import("factor_source.zig");
fn sample(a: A) !source.Source {
    return source.compile(a, .{ .bits = 2, .pins = &.{0}, .vertices = &.{
        .{ .ids = &.{ 0, 1 }, .data = &.{ 1, 0, 0, -1 } },
        .{ .ids = &.{1}, .data = &.{ 1, 1 } },
    }, .copies = 1, .w = 1, .shifts = &.{ 0, 0 } }, .{ .padding = .{ .minimum = 2 } });
}
test "a low correction leaves the active branch and retains its original exponent" {
    const a = t.allocator;
    var s = try sample(a);
    defer s.deinit();
    const x = Input{ .layout = s.layout, .view = s.view, .exponent = -2 };
    const u: []const i8 = &.{1};
    const z: []const i8 = &.{ 1, 0 };
    const extra = motif.Term{ .exponent = -4, .maps = .{ .dense = .{ u, u, z, z, u, u } } };
    var correction = extra;
    correction.class = .low;
    correction.maps.dense[0] = &.{-1};
    var menu = try motif.Book.init(a, 1, 1, &.{.{
        .direction = .{ 0, 1 },
        .terms = &.{ motif.routed(.{ 0, 1 }, .m), extra, correction },
        .correction_bits = 0,
        .precision = .{ .width = 1, .high = 2, .low = 2, .extra = 2, .selector_bits = 1 },
    }}, .{});
    defer menu.deinit();
    var sub = auto;
    sub.reports.low = 0;
    sub.book = menu;
    var result = try compile(a, x, &.{ .{ .substitute = sub }, .normalize }, .{});
    defer result.deinit();
    const search = @import("factor_search.zig");
    const measured = try search.Cost.measure(result, 1 << 38);
    try t.expect(measured.kept > 0 and measured.discarded > 0);
    try t.expectError(error.OperationBudgetExceeded, search.Cost.measure(result, measured.total() - 1));
    var best = try search.find(a, x, .{ .actions = &.{.{ .substitute = sub }}, .depth = 1 });
    defer best.deinit();
    try t.expect(best.complete and best.infeasible == 0 and best.saved() == 0);
    try t.expect(result.stats.discarded > 0);
    try t.expect(result.stats.kept > 0);
    for ([_]u1{ 0, 1 }) |pin| {
        var y = try result.replay(a, x, &.{pin}, 1 << 38);
        defer y.deinit();
        try t.expectEqual(measured.kept, y.kept.work);
        try t.expectEqual(measured.discarded, y.discarded.work);
        var exact = try Sum.fromAtom(a, .{ .m = if (pin == 0) 17 else -16, .exp = -6 });
        defer exact.deinit(a);
        try t.expect(try exact.eql(a, y.kept.value));
        try t.expectEqual(if (pin == 0) @as(i8, -1) else 0, y.discarded.value.signum());
        if (pin == 0) try t.expectEqual(-6, y.discarded.value.logFloor().?);
    }
}

test "a cut stays shared after normalization and substitution with lane extension" {
    const a = t.allocator;
    const l = Layout{ .bases = 2, .lanes = 4, .arcs = &.{
        .{ .from = 0, .to = 1, .shift = 0, .widths = &.{ 1, 0, 0, 0 } },
        .{ .from = 0, .to = 1, .shift = 0, .widths = &.{ 0, 0, 0, 0 } },
        .{ .from = 1, .to = 0, .shift = 0, .widths = &.{ 0, 0, 0, 0 } },
        .{ .from = 1, .to = 0, .shift = 0, .widths = &.{ 0, 0, 0, 0 } },
    } };
    const limits = (graph.Limits{}).lookup;
    var one = try truth.compile(a, 0, &.{1}, limits);
    defer one.deinit();
    var sign = try truth.compile(a, 1, &.{ 1, -1 }, limits);
    defer sign.deinit();
    var last = try truth.compile(a, 1, &.{ 0, 1 }, limits);
    defer last.deinit();
    var g = try graph.fromLayout(a, l, .{ .legs = &.{ 0, 0 }, .sites = &.{ 1, 0, 0, 0, 2, 0, 0, 0 }, .recipes = &.{ one.prepared, sign.prepared, last.prepared } }, .{});
    defer g.deinit();
    const x = Input{ .layout = l, .view = g.view };
    const ops = [_]Action{ .{ .regroup = .{ .parameters = .{ .reference = 4, .high = 4, .d = 2, .r = 4, .tight = true }, .options = .{ .cut_padding = 2 } } }, .normalize, .{ .substitute = auto }, .compact, .{ .substitute = auto } };
    var result = try compile(a, x, &ops, .{ .readback = true });
    defer result.deinit();
    try t.expectEqual(2, result.stats.expansions);
    try t.expect(result.stats.removed_units > 0);
    try t.expectEqual(32, result.stats.peak_traffic);
    var y = try result.replay(a, x, &.{}, 1 << 36);
    defer y.deinit();
    try t.expectEqual(-1, y.kept.value.signum());
    try t.expectEqual(1, y.kept.paths);
}

test "degree restoration before two compacted substitutions with read-only pins" {
    const a = t.allocator;
    var s = try source.compile(a, .{ .bits = 1, .pins = &.{0}, .vertices = &.{
        .{ .ids = &.{0}, .data = &.{ 1, -1 } },
        .{ .ids = &.{}, .data = &.{1} },
    }, .copies = 2, .w = 1, .shifts = &.{0} }, .{ .padding = .{ .minimum = 2 } });
    defer s.deinit();
    const x = Input{ .layout = s.layout, .view = s.view, .exponent = 27 };
    const ops = [_]Action{ .{ .degree = .{} }, .compact, .{ .substitute = auto }, .compact, .{ .substitute = auto } };
    var y = try compile(a, x, &ops, .{});
    defer y.deinit();
    try t.expectEqual(2, y.stats.expansions);
    for (0..4) |i| {
        const bits = [_]u1{ @truncate(i), @truncate(i >> 1) };
        var r = try y.replay(a, x, &bits, 1 << 30);
        defer r.deinit();
        try t.expectEqual(if (bits[0] == bits[1]) @as(i8, 1) else -1, r.kept.value.signum());
        try t.expectEqual(27, r.kept.value.logFloor().?);
    }
    try t.expectError(error.OperationBudgetExceeded, y.replay(a, x, &.{ 0, 0 }, 1));
}

test "freezing a subfield preserves the free leg and conflicting supports" {
    const a = t.allocator;
    const l = Layout{ .bases = 2, .lanes = 1, .arcs = &.{
        .{ .from = 0, .to = 1, .shift = 0, .widths = &.{3} },
        .{ .from = 0, .to = 1, .shift = 0, .widths = &.{0} },
        .{ .from = 1, .to = 0, .shift = 0, .widths = &.{0} },
        .{ .from = 1, .to = 0, .shift = 0, .widths = &.{0} },
    } };
    const lim = (graph.Limits{}).lookup;
    var left = try truth.compile(a, 3, &.{ 0, 0, 0, 0, 1, -1, 0, 0 }, lim);
    defer left.deinit();
    for ([_][8]i8{
        .{ 1, 1, -1, 1, -1, 1, 1, 1 },
        .{ 1, 1, 1, 1, 0, 0, 0, 0 },
        .{ 0, 0, 0, 0, 0, 0, 0, 0 },
    }, 0..) |values, i| {
        var right = try truth.compile(a, 3, &values, lim);
        defer right.deinit();
        var g = try graph.fromLayout(a, l, .{ .legs = &.{ 0, 0 }, .sites = &.{ 0, 1 }, .recipes = &.{ left.prepared, right.prepared } }, .{});
        defer g.deinit();
        const x = Input{ .layout = l, .view = g.view };
        var y = try compile(a, x, &.{ .freeze, .normalize, .compact }, .{});
        defer y.deinit();
        var z = try y.replay(a, x, &.{}, 1 << 22);
        defer z.deinit();
        if (i == 0) {
            try t.expectEqual(2, y.stats.frozen_bits);
            try t.expectEqual(2, z.kept.paths);
            try t.expectEqual(-1, z.kept.value.signum());
            try t.expectEqual(1, z.kept.value.logFloor().?);
        } else try t.expectEqual(0, z.kept.paths);
    }
}

test "support restriction preserves all pairs of ternary unary factors" {
    const a = t.allocator;
    const l = Layout{ .bases = 2, .lanes = 1, .arcs = &.{
        .{ .from = 0, .to = 1, .shift = 0, .widths = &.{1} },
        .{ .from = 0, .to = 1, .shift = 0, .widths = &.{0} },
        .{ .from = 1, .to = 0, .shift = 0, .widths = &.{0} },
        .{ .from = 1, .to = 0, .shift = 0, .widths = &.{0} },
    } };
    const lim = (graph.Limits{}).lookup;
    const vals = [_]i8{ -1, 0, 1 };
    for (0..81) |k| {
        const m = [2]i8{ vals[k % 3], vals[k / 3 % 3] };
        const n = [2]i8{ vals[k / 9 % 3], vals[k / 27] };
        var left = try truth.compile(a, 1, &m, lim);
        defer left.deinit();
        var right = try truth.compile(a, 1, &n, lim);
        defer right.deinit();
        var g = try graph.fromLayout(a, l, .{ .legs = &.{ 0, 0 }, .sites = &.{ 0, 1 }, .recipes = &.{ left.prepared, right.prepared } }, .{});
        defer g.deinit();
        var pool = std.heap.ArenaAllocator.init(a);
        defer pool.deinit();
        var budget: u128 = 256;
        const result = try @import("factor_freeze.zig").round(a, pool.allocator(), g.view, .{}, &budget);
        const y = try result.contract(a, &.{}, 1 << 20);
        const first = m[0] * n[0];
        const second = m[1] * n[1];
        try t.expectEqual(first + second, y.value);
        try t.expectEqual(@abs(first) + @abs(second), y.surviving);
        try t.expectEqual(@as(usize, @intFromBool(first * second != 0)), result.shared);
    }
}
