//! Lift the structural plans for degree restoration and lane repacking
//! to actual local trees. Copy paths impose equality, and each cut becomes
//! two named arguments tied by one (possibly padded) shared packet.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const graph = @import("factor_graph.zig");
const edges = @import("factor_boundary.zig");
const lanes = @import("lanes.zig");
const restore = @import("restore.zig");
const repack = @import("repack.zig");
const tasks = @import("tasks.zig");
const tree = tasks.tree;
const truth = @import("task_truth.zig");
const energy = @import("energy.zig");
const Layout = energy.Layout;

pub const Config = struct {
    graph: graph.Limits = .{},
    cuts: edges.Limits = .{},
    /// Retain all previously cut fields. Null means every open bit is
    /// a genuine external input.
    prior: ?edges.Boundary = null,
    fields: usize = 1 << 24,
    segments: usize = 1 << 24,
};

pub const Grouping = struct {
    overhead: usize,
    parameters: lanes.Parameters,
    choice: lanes.Plan,
    options: repack.Options,
    plan: repack.Plan,
};

pub const Route = union(enum) {
    degree: restore.Plan,
    regroup: Grouping,

    fn layout(r: Route) Layout {
        return switch (r) {
            .degree => |p| p.layout,
            .regroup => |x| x.plan.layout,
        };
    }
    fn path(r: Route, id: usize) ![]const restore.Segment {
        return switch (r) {
            .degree => |p| p.path(id),
            .regroup => |x| x.plan.path(id),
        };
    }

    fn verify(r: Route, a: A, old: Layout, cfg: Config) !void {
        const next = r.layout();
        if (try math.mul(usize, next.bases, next.lanes) > cfg.graph.positions) return error.PositionLimit;
        if (try math.mul(usize, next.arcs.len, next.lanes) > cfg.fields or try math.mul(usize, old.arcs.len, old.lanes) > cfg.fields) return error.FieldLimit;
        switch (r) {
            .degree => |p| {
                if (p.segments.len > cfg.segments) return error.SegmentLimit;
                try p.verify(a, old);
            },
            .regroup => |x| {
                if (x.plan.segments.len > cfg.segments) return error.SegmentLimit;
                if (x.plan.cuts.len > cfg.cuts.fields) return error.FieldLimit;
                _ = try repack.verify(a, x.plan, old, x.overhead, x.parameters, x.choice, x.options);
            },
        }
    }

    /// Map the old position to its new base and residual lane. All
    /// arguments of that factor move to this one destination.
    fn placement(r: Route, old: Layout, out: []usize) !void {
        const next = r.layout();
        switch (r) {
            .degree => {
                const d = try old.degree();
                for (out, 0..) |*dst, k| {
                    const i = k / old.lanes;
                    const j = k % old.lanes;
                    dst.* = (i * d + j % d) * next.lanes + j / d;
                }
            },
            .regroup => |x| {
                const n = x.parameters.r;
                const low = x.choice.transform.low;
                var base: usize = 0;
                for (x.choice.group_sizes, 0..) |size, v| {
                    for (0..old.lanes) |j| {
                        const id = try x.choice.transform.new(j);
                        const target = base + id / low % n / size;
                        const lane = id / low / n * low + id % low;
                        if (target >= x.plan.roots or lane >= next.lanes) return error.InvalidPosition;
                        out[v * old.lanes + j] = target * next.lanes + lane;
                    }
                    base += n / size;
                }
                if (base != x.plan.roots) return error.InvalidShape;
            },
        }
    }
};

pub const Output = struct {
    store: graph.Store,
    layout: Layout,
    view: graph.View,
    boundary: edges.Boundary,
    /// Host of each old site in the new graph.
    destination: []const usize,
    /// Old active bits to new active bits followed by *new* cut packets.
    /// Previously cut packets remain at the front of the cut list.
    wiring: repack.Wiring,
    forest: tasks.grouped.Forest,
    inherited: usize,
    relays: usize,

    pub fn deinit(s: *Output) void {
        s.store.deinit();
        s.* = undefined;
    }

    pub fn evaluate(s: Output, a: A, open: []const u1, old_cuts: []const u1, old_shared: []const u1) !i8 {
        if (old_cuts.len != s.inherited or s.wiring.active != s.view.shared) return error.InvalidShape;
        try s.forest.check(s.wiring);
        const message = try a.alloc(u1, s.wiring.origin.len);
        defer a.free(message);
        try s.wiring.push(old_shared, message);
        const cuts = try a.alloc(u1, s.boundary.traffic);
        defer a.free(cuts);
        if (old_cuts.len > cuts.len or message.len - s.view.shared != cuts.len - old_cuts.len) return error.InvalidShape;
        @memcpy(cuts[0..old_cuts.len], old_cuts);
        @memcpy(cuts[old_cuts.len..], message[s.view.shared..]);
        const extended = try a.alloc(u1, s.view.open);
        defer a.free(extended);
        try s.boundary.expand(open, cuts, extended);
        return s.view.evaluate(a, extended, message[0..s.view.shared]);
    }
};

const Slices = std.ArrayList(tree.Slice);

const Link = struct { left: usize, right: usize, count: usize };
const Site = struct {
    children: std.ArrayList(usize) = .empty,
    open: std.ArrayList(usize) = .empty,
    ties: std.ArrayList(Link) = .empty,
    inputs: usize = 0,

    fn extend(p: *Site, a: A, logical: usize, count: usize) !usize {
        const start = p.open.items.len;
        const new = try p.open.addManyAsSlice(a, count);
        for (new, 0..) |*v, i| v.* = logical + i;
        return start;
    }
    fn arguments(p: *Site, count: usize) !usize {
        const j = p.inputs;
        p.inputs = try math.add(usize, p.inputs, count);
        return j;
    }
};

fn append(a: A, list: *Slices, first: usize, count: usize) !void {
    if (count == 0) return;
    if (list.items.len > 0) {
        const end = &list.items[list.items.len - 1];
        if (end.first + end.count == first) {
            end.count = try math.add(usize, end.count, count);
            return;
        }
    }
    try list.append(a, .{ .source = .argument, .first = first, .count = count });
}

const Mark = struct { left: usize, right: usize, first: usize };
const Active = struct {
    id: []?usize,
    fields: []const graph.Field,
    wires: []const graph.Wire,
    bits: usize,

    fn init(a: A, l: Layout, sites: []Site, limit: usize) !Active {
        const ids = try a.alloc(?usize, l.arcs.len * l.lanes);
        @memset(ids, null);
        var count: usize = 0;
        for (l.arcs) |arc| for (arc.widths) |w| {
            if (w != 0) count += 1;
        };
        if (count > limit) return error.TrafficLimit;
        const fields = try a.alloc(graph.Field, count);
        const wires = try a.alloc(graph.Wire, count);
        var n: usize = 0;
        var first: usize = 0;
        for (l.arcs, 0..) |arc, i| for (arc.widths, 0..) |w, j| {
            if (w == 0) continue;
            if (w > limit - first) return error.TrafficLimit;
            const src = arc.from * l.lanes + j;
            const dst = arc.to * l.lanes + (j ^ arc.shift);
            ids[i * l.lanes + j] = n;
            fields[n] = .{ .arc = i, .from = src, .to = dst, .width = w };
            wires[n] = .{ .field = fields[n], .first = first, .send = try sites[src].arguments(w), .receive = try sites[dst].arguments(w) };
            first += w;
            n += 1;
        };
        return .{ .id = ids, .fields = fields, .wires = wires, .bits = first };
    }
};

const Copies = struct {
    origin: []?usize,
    first: []usize,
    parent: []usize,
    depth: []usize,
    repeated: usize = 0,

    fn init(mem: A, before: usize, n: usize) !Copies {
        const first = try mem.alloc(usize, before);
        @memset(first, n);
        const origin = try mem.alloc(?usize, n);
        @memset(origin, null);
        const parent = try mem.alloc(usize, n);
        for (parent, 0..) |*v, i| v.* = i;
        const depth = try mem.alloc(usize, n);
        @memset(depth, 0);
        return .{ .origin = origin, .first = first, .parent = parent, .depth = depth };
    }
    fn record(c: *Copies, old: graph.Wire, first: usize, prev: ?usize) !void {
        for (0..old.field.width) |k| {
            const p = old.first + k;
            const j = first + k;
            if (j >= c.origin.len or c.origin[j] != null) return error.MultipleOrigins;
            if (prev) |at| {
                if (c.origin[at + k] != p) return error.InvalidRelay;
                c.parent[j] = at + k;
                c.depth[j] = c.depth[at + k] + 1;
                c.repeated += 1;
            } else {
                if (c.first[p] != c.origin.len) return error.MultipleOrigins;
                c.first[p] = j;
            }
            c.origin[j] = p;
        }
    }
};

const Work = struct {
    mem: A,
    temp: A,
    cfg: Config,
    source: graph.View,
    prior: edges.Boundary,
    route: Route,
    host: []const usize,
    sites: []Site,
    arguments: []Slices,
    marks: []Mark = &.{},
    active: Active = undefined,
    copies: Copies = undefined,

    fn inherited(w: *Work) !void {
        for (w.source.sites, w.host, w.arguments, 0..) |s, i, *args, j| {
            if (i >= w.sites.len) return error.InvalidPosition;
            const p = &w.sites[i];
            try p.children.append(w.temp, j);
            try append(w.temp, args, p.open.items.len, s.open.len);
            try p.open.appendSlice(w.mem, s.open);
        }
    }

    fn packets(w: *Work) !edges.Boundary {
        if (w.route == .degree) return w.prior.move(w.mem, w.host, &.{}, w.cfg.cuts);
        const x = w.route.regroup;
        const l = x.plan.layout;
        const plan = x.plan;
        const low = x.choice.transform.low;
        if (plan.cuts.len % low != 0 or plan.cuts.len / low > w.cfg.cuts.groups) return error.InvalidCut;
        const extra = try w.mem.alloc(edges.Packet, plan.cuts.len / low);
        w.marks = try w.temp.alloc(Mark, plan.cuts.len);
        var next: usize = w.source.open;
        var traffic: usize = 0;
        for (extra, 0..) |*packet, k| {
            const fields = try w.mem.alloc(edges.Field, low);
            var shift: usize = 0;
            for (fields, 0..) |*f, i| {
                const id = k * low + i;
                const cut = plan.cuts[id];
                if (i == 0) shift = cut.to.lane % low;
                if (cut.from.lane % low != i or cut.to.lane % low != i ^ shift) return error.InvalidCut;
                if (cut.width > (w.cfg.graph.open - next) / 2) return error.OpenLimit;
                if (cut.padded > w.cfg.cuts.bits - traffic) return error.TrafficLimit;
                const u = cut.from.base * l.lanes + cut.from.lane;
                const v = cut.to.base * l.lanes + cut.to.lane;
                f.* = .{ .from = u, .to = v, .width = cut.width };
                const left = try w.sites[u].extend(w.mem, next, cut.width);
                const right = try w.sites[v].extend(w.mem, next + cut.width, cut.width);
                w.marks[id] = .{ .left = left, .right = right, .first = traffic };
                next += 2 * cut.width;
                traffic += cut.padded;
            }
            packet.* = .{ .shift = shift, .fields = fields, .padding = x.options.cut_padding };
        }
        return w.prior.move(w.mem, w.host, extra, w.cfg.cuts);
    }

    fn place(w: *Work, old: graph.Wire) !void {
        const f = old.field;
        const src = w.host[f.from];
        const dst = w.host[f.to];
        const id = f.arc * w.source.lanes + f.from % w.source.lanes;
        const path = try w.route.path(id);
        const len = f.width;
        if (path.len == 0) {
            if (w.route != .regroup) return error.InvalidPath;
            const x = w.route.regroup.plan;
            const cut = try x.cut(id) orelse return error.InvalidCut;
            const loc = w.marks[x.fields[id].offset];
            if (cut.from.base * x.layout.lanes + cut.from.lane != src or cut.to.base * x.layout.lanes + cut.to.lane != dst or cut.width != len) return error.InvalidCut;
            try append(w.temp, &w.arguments[f.from], loc.left, len);
            try append(w.temp, &w.arguments[f.to], loc.right, len);
            try w.copies.record(old, w.active.bits + loc.first, null);
            return;
        }
        const lanes_out = w.route.layout().lanes;
        var previous: ?usize = null;
        var pos = src;
        var arrival: usize = 0;
        for (path) |s| {
            const index = w.active.id[s.arc * lanes_out + s.lane] orelse return error.InvalidPath;
            const wire = w.active.wires[index];
            if (wire.field.from != pos or s.offset > wire.field.width or len > wire.field.width - s.offset) return error.InvalidPath;
            const start = wire.send + s.offset;
            if (previous == null) {
                try append(w.temp, &w.arguments[f.from], start, len);
            } else try w.sites[pos].ties.append(w.temp, .{ .left = arrival, .right = start, .count = len });
            const first = wire.first + s.offset;
            try w.copies.record(old, first, previous);
            previous = first;
            arrival = wire.receive + s.offset;
            pos = wire.field.to;
        }
        if (pos != dst) return error.InvalidPath;
        try append(w.temp, &w.arguments[f.to], arrival, len);
    }

    /// A width need not be a power of two. A uniform leaf checks a
    /// power-of-two run of equal bits in one operation per replica.
    fn ties(w: Work, b: *truth.Builder, list: *std.ArrayList(tree.Child), link: Link) !void {
        var k: usize = 0;
        while (k < link.count) {
            const count = math.floorPowerOfTwo(usize, link.count - k);
            const root = try b.leaf(.{ .legs = 2, .copies = count, .data = &.{ 1, 0, 0, 1 } });
            const fields = try w.temp.alloc(tree.Slice, 2);
            fields[0] = .{ .source = .argument, .first = link.left + k, .count = count };
            fields[1] = .{ .source = .argument, .first = link.right + k, .count = count };
            try list.append(w.temp, .{ .root = root, .fields = fields });
            k += count;
        }
    }

    fn direct(w: Work, p: Site) ?usize {
        if (p.ties.items.len != 0 or p.children.items.len != 1) return null;
        const id = p.children.items[0];
        const args = w.arguments[id].items;
        if (p.inputs == 0 and args.len == 0) return w.source.sites[id].recipe;
        if (args.len != 1 or args[0].first != 0 or args[0].count != p.inputs) return null;
        return w.source.sites[id].recipe;
    }

    fn program(w: Work, p: Site, b: *truth.Builder, plain: ?usize) !void {
        if (plain) |id| {
            _ = try b.append(w.source.recipes[id]);
            return;
        }
        var children: std.ArrayList(tree.Child) = .empty;
        for (p.children.items) |id| {
            const old = w.source.recipes[w.source.sites[id].recipe];
            const root = try b.append(old);
            try children.append(w.temp, .{ .root = root, .fields = w.arguments[id].items });
        }
        for (p.ties.items) |e| try w.ties(b, &children, e);
        if (children.items.len == 0) {
            if (p.inputs != 0) return error.InvalidArity;
            _ = try b.leaf(.{ .legs = 0, .data = &.{1} });
        } else _ = try b.join(p.inputs, .{ .children = children.items });
    }

    fn finish(w: Work, l: Layout) !graph.View {
        var recipes: std.ArrayList(tree.Prepared) = .empty;
        const known = try w.temp.alloc(?usize, w.source.recipes.len);
        @memset(known, null);
        var blank: ?usize = null;
        var nodes = w.cfg.graph.nodes;
        const sites = try w.mem.alloc(graph.Site, w.sites.len);
        for (w.sites, sites) |p, *dst| {
            const plain = w.direct(p);
            const slot: ?*?usize = if (plain) |id| &known[id] else if (p.ties.items.len == 0 and p.children.items.len == 0) &blank else null;
            if (slot) |s| if (s.*) |ri| {
                dst.* = .{ .open = p.open.items, .recipe = ri };
                continue;
            };
            var b = truth.Builder{ .mem = w.mem, .max_nodes = nodes };
            try w.program(p, &b, plain);
            nodes -= b.nodes.items.len;
            const id = recipes.items.len;
            if (slot) |s| s.* = id;
            try recipes.append(w.mem, try (try b.finish()).prepare(w.mem, w.cfg.graph.lookup));
            dst.* = .{ .open = p.open.items, .recipe = id };
        }
        return graph.assemble(w.mem, l.bases, l.lanes, try l.degree(), sites, recipes.items, w.active.fields, w.cfg.graph);
    }
};

fn clone(mem: A, l: Layout) !Layout {
    const arcs = try mem.dupe(energy.Arc, l.arcs);
    const zero = try mem.alloc(usize, l.lanes);
    @memset(zero, 0);
    for (arcs) |*e| e.widths = if (std.mem.indexOfNone(usize, e.widths, &.{0}) != null)
        try mem.dupe(usize, e.widths)
    else
        zero;
    return .{ .arcs = arcs, .bases = l.bases, .lanes = l.lanes };
}

pub fn compile(a: A, old: Layout, g: graph.View, r: Route, cfg: Config) !Output {
    try g.validate(a, cfg.graph);
    try g.matches(a, old);
    const prior = cfg.prior orelse edges.Boundary{ .pins = g.open };
    try prior.validate(a, g);
    try r.verify(a, old, cfg);
    const next = r.layout();
    var store = try graph.Store.init(a);
    errdefer store.deinit();
    const mem = store.mem();
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const temp = scratch.allocator();
    const host = try mem.alloc(usize, g.sites.len);
    try r.placement(old, host);
    var w = Work{ .mem = mem, .temp = temp, .cfg = cfg, .source = g, .prior = prior, .route = r, .host = host, .sites = try temp.alloc(Site, next.bases * next.lanes), .arguments = try temp.alloc(Slices, g.sites.len) };
    @memset(w.sites, .{});
    @memset(w.arguments, .empty);
    try w.inherited();
    const boundary = try w.packets();
    for (w.sites) |*p| p.inputs = p.open.items.len;
    w.active = try Active.init(temp, next, w.sites, cfg.graph.shared);
    const total = try math.add(usize, w.active.bits, boundary.traffic - prior.traffic);
    w.copies = try Copies.init(mem, g.shared, total);
    for (g.wires) |u| try w.place(u);
    const copies = w.copies;
    const wiring = repack.Wiring{ .a = mem, .first = copies.first, .origin = copies.origin, .active = w.active.bits };
    const forest = tasks.grouped.Forest{ .parent = copies.parent, .depth = copies.depth };
    try forest.check(wiring);
    const l = try clone(mem, next);
    const view = try w.finish(l);
    try view.matches(a, l);
    try boundary.validate(a, view);
    if (view.shared != w.active.bits or view.wires.len != w.active.wires.len) return error.InconsistentLayout;
    for (view.wires, w.active.wires) |u, v| if (!std.meta.eql(u, v)) return error.FieldMismatch;
    return .{ .store = store, .layout = l, .view = view, .boundary = boundary, .destination = host, .wiring = wiring, .forest = forest, .inherited = prior.traffic, .relays = copies.repeated };
}

pub fn restoreDegree(a: A, old: Layout, g: graph.View, options: restore.Options, cfg: Config) !Output {
    var plan = try restore.compile(a, old, options);
    defer plan.deinit();
    return compile(a, old, g, .{ .degree = plan }, cfg);
}

pub fn regroup(a: A, old: Layout, g: graph.View, overhead: usize, p: lanes.Parameters, options: repack.Options, cfg: Config) !Output {
    var choice = try lanes.choose(a, old, overhead, p);
    defer choice.deinit();
    var plan = try repack.compile(a, old, overhead, p, choice, options);
    defer plan.deinit();
    return compile(a, old, g, .{ .regroup = .{ .plan = plan, .parameters = p, .overhead = overhead, .options = options, .choice = choice } }, cfg);
}

const source = @import("factor_source.zig");
const terminal = @import("factor_tasks.zig");
const G = @import("program.zig").Gate;

fn sample(a: A, n: usize, w: usize) !source.Source {
    return source.fromProgram(a, .{
        .program = .{ .bits = 2, .pins = &.{0}, .gates = &.{ G.equal(0, 1), G.sign(1) } },
        .copies = n,
        .interval = w,
        .shifts = &.{ 0, n - 1 },
    }, .{ .padding = .{ .minimum = 2 } });
}

fn trial(a: A, s: source.Source) !void {
    var r = try restoreDegree(a, s.layout, s.view, .{}, .{});
    defer r.deinit();
    try t.expectEqual(4, r.view.bases);
    try t.expectEqual(1, r.view.lanes);
    try t.expect(r.relays > 0);
    const u = try r.view.contract(a, &.{ 1, 0 }, 1 << 18);
    try t.expectEqual(-1, u.value);
    try t.expectEqual(1, u.surviving);
}

test "restore the degree with actual equality relays and one surviving copy assignment" {
    const a = t.allocator;
    var s = try sample(a, 2, 1);
    defer s.deinit();
    try t.checkAllAllocationFailures(a, trial, .{s});
}

test "restore all assignments of a three-bit segment and check the path inverse" {
    const a = t.allocator;
    // Widths need not be powers of two on a relay path.
    const l = Layout{ .bases = 2, .lanes = 2, .arcs = &.{
        .{ .from = 0, .to = 1, .widths = &.{ 0, 3 }, .shift = 0 },
        .{ .from = 0, .to = 1, .widths = &.{ 0, 0 }, .shift = 0 },
        .{ .from = 1, .to = 0, .widths = &.{ 0, 0 }, .shift = 0 },
        .{ .from = 1, .to = 0, .widths = &.{ 0, 0 }, .shift = 0 },
    } };
    var unit = try truth.compile(a, 0, &.{1}, (graph.Limits{}).lookup);
    defer unit.deinit();
    var row = try truth.compile(a, 3, &.{ 1, -1, 0, 0, 1, 0, -1, 1 }, (graph.Limits{}).lookup);
    defer row.deinit();
    var g = try graph.fromLayout(a, l, .{ .legs = &.{ 0, 0 }, .sites = &.{ 0, 1, 0, 1 }, .recipes = &.{ unit.prepared, row.prepared } }, .{});
    defer g.deinit();
    var r = try restoreDegree(a, l, g.view, .{}, .{});
    defer r.deinit();
    try t.expectEqual(6, r.relays);
    for (0..8) |n| {
        const bits = [_]u1{ @truncate(n), @truncate(n >> 1), @truncate(n >> 2) };
        const val = try g.view.evaluate(a, &.{}, &bits);
        try t.expectEqual(val, try r.evaluate(a, &.{}, &.{}, &bits));
    }
    var physical: [9]u1 = undefined;
    try r.wiring.push(&.{ 0, 0, 0 }, &physical);
    for (&physical) |*x| {
        x.* = 1;
        try t.expectEqual(0, try r.view.evaluate(a, &.{}, &physical));
        var old: [3]u1 = undefined;
        try t.expectError(error.InconsistentCopy, r.wiring.pull(&physical, &old));
        x.* = 0;
    }
    const z = try r.view.contract(a, &.{}, 1 << 28);
    try t.expectEqual(5, z.value);
    try t.expectEqual(5, z.surviving);
    const parent = @constCast(r.forest.parent);
    const child = std.mem.indexOfScalar(usize, r.forest.depth, 1).?;
    parent[child] = child;
    try t.expectError(error.InvalidRelay, r.forest.check(r.wiring));
}

test "regroup low-bit leaves before sending one setting to the bounded dictionary" {
    const a = t.allocator;
    var s = try sample(a, 4, 1);
    defer s.deinit();
    const p = lanes.Parameters{ .reference = 16, .d = 2, .r = 4, .high = 4, .tight = true };
    var u = try regroup(a, s.layout, s.view, 0, p, .{}, .{});
    defer u.deinit();
    const open = [_]u1{ 1, 0, 1, 1 };
    for (0..16) |n| {
        var bits: [4]u1 = undefined;
        for (&bits, 0..) |*v, i| v.* = @truncate(n >> @intCast(i));
        try t.expectEqual(try s.view.evaluate(a, &open, &bits), try u.evaluate(a, &open, &.{}, &bits));
    }
    var out = try terminal.compile(a, &.{.{ .view = u.view, .cuts = u.boundary }}, .{});
    defer out.deinit();
    var y = try out.contract(a, &open, 1 << 36);
    defer y.deinit();
    try t.expectEqual(-1, y.value.signum());
    try t.expectEqual(1, y.paths);
}

test "an exceptional six-bit field and live relay paths share one padded task dictionary" {
    const a = t.allocator;
    const heavy = [_]usize{ 6, 0, 0, 0 };
    const zero = [_]usize{0} ** 4;
    const one = [_]usize{ 0, 1, 0, 0 };
    var arcs: [8]energy.Arc = undefined;
    for (&arcs, 0..) |*edge, i| {
        const v = i % 4;
        edge.* = .{ .from = v, .to = (v + 1) % 4, .shift = i % 4, .widths = if (i == 0) &heavy else if (v == 2) &one else &zero };
    }
    const l = Layout{ .bases = 4, .lanes = 4, .arcs = &arcs };
    const p = lanes.Parameters{ .reference = 32, .d = 2, .r = 4, .high = 4, .tight = true };
    const limits = (graph.Limits{}).lookup;
    var unit = try truth.compile(a, 0, &.{1}, limits);
    defer unit.deinit();
    var sign = try truth.compile(a, 6, &([_]i8{-1} ++ [_]i8{0} ** 63), limits);
    defer sign.deinit();
    var accept = try truth.compile(a, 6, &([_]i8{1} ** 64), limits);
    defer accept.deinit();
    var eq = try truth.compile(a, 2, &.{ 1, 0, 0, 1 }, limits);
    defer eq.deinit();
    var site = [_]usize{0} ** 16;
    site[0] = 1;
    site[4] = 2;
    site[9] = 3;
    site[15] = 3;
    var g = try graph.fromLayout(a, l, .{ .legs = &.{ 0, 0, 0, 0 }, .sites = &site, .recipes = &.{ unit.prepared, sign.prepared, accept.prepared, eq.prepared } }, .{});
    defer g.deinit();
    var out = try regroup(a, l, g.view, 0, p, .{ .cut_padding = 6 }, .{});
    defer out.deinit();
    try t.expectEqual(6, out.wiring.active);
    try t.expectEqual(6, out.boundary.active);
    try t.expectEqual(144, out.boundary.traffic);
    for (0..256) |n| {
        var bits: [8]u1 = undefined;
        for (&bits, 0..) |*v, i| v.* = @truncate(n >> @intCast(i));
        const val = try g.view.evaluate(a, &.{}, &bits);
        try t.expectEqual(val, try out.evaluate(a, &.{}, &.{}, &bits));
    }
    var term = try terminal.compile(a, &.{.{ .view = out.view, .cuts = out.boundary }}, .{});
    defer term.deinit();
    try t.expectEqual(150, term.terms[0].plan.report.traffic);
    try t.expectEqual(138, term.terms[0].plan.report.padding);
    const ref = try g.view.contract(a, &.{}, 1 << 28);
    try t.expectEqual(-2, ref.value);
    var z = try term.contract(a, &.{}, 1 << 33);
    defer z.deinit();
    try t.expectEqual(2, z.paths);
    try t.expectEqual(-1, z.value.signum());
    try t.expectEqual(1, z.value.logFloor().?);
    var machine = try term.program(a, 0, .{});
    defer machine.deinit();
    const ram = try machine.contract(a, &.{}, 1 << 34);
    try t.expectEqual(ref.value, ram.value);
    try t.expectEqual(ref.surviving, ram.surviving);
    const bad = term.terms[0].plan;
    const k = std.mem.indexOfScalar(usize, bad.active, 6) orelse bad.active.len - 1;
    const target = bad.active[k];
    for (bad.queries) |q| for (@constCast(q.locations)) |*loc| {
        if (!loc.open and loc.index == target) {
            loc.index += 1;
            try t.expectError(error.WrongBinding, terminal.checkCuts(a, out.view, out.boundary, bad));
            loc.index -= 1;
            return;
        }
    };
    return error.MissingCut;
}
