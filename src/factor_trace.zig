//! Read back the subtrees, physical pins, shared offsets and bound slots
//! of a compiled step. The readback starts from the serialized recipes,
//! independently of the builder's temporary arrays.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const g = @import("factor_graph.zig");
const f = @import("factor_fusion.zig");
const m = @import("motif.zig");
const reports = @import("shrink_reports.zig");
const slots = @import("slots.zig");
const tree = @import("task_tree.zig");
const six = @import("energy.zig").six;

pub const Trace = struct {
    allocator: A,
    /// First all old half-bits (arc, lane, bit, side), then fields in
    /// occurrence and supply-edge order. Null indicates a fixed selector.
    index: []const ?usize,
    fixed: []const u1,
    /// Physical order is the shared wires, followed by the private
    /// variables in base and lane order.
    origin: []const usize,
    shared: usize,
    halves: usize,
    children: usize,

    pub fn deinit(x: *Trace) void {
        x.allocator.free(x.index);
        x.allocator.free(x.fixed);
        x.allocator.free(x.origin);
        x.* = undefined;
    }
    pub fn validate(x: Trace) !void {
        if (x.index.len != x.fixed.len or x.shared > x.origin.len or x.halves > x.index.len) return error.InvalidShape;
        for (x.origin, 0..) |i, j| {
            if (i >= x.index.len or x.index[i] != j) return error.InvalidInverse;
        }
        for (x.index, 0..) |maybe, i| {
            if (maybe) |j| {
                if (j >= x.origin.len or x.origin[j] != i) return error.InvalidAddress;
            } else if (i < x.halves) return error.FixedDemand;
        }
    }
    pub fn push(x: Trace, physical: []const u1, formal: []u1) !void {
        try x.validate();
        if (physical.len != x.origin.len or formal.len != x.index.len) return error.InvalidShape;
        for (x.index, x.fixed, formal) |maybe, bit, *dst| dst.* = if (maybe) |j| physical[j] else bit;
    }
    pub fn pull(x: Trace, formal: []const u1, physical: []u1) !void {
        try x.validate();
        if (physical.len != x.origin.len or formal.len != x.index.len) return error.InvalidShape;
        for (x.index, x.fixed, formal) |maybe, bit, v| if (maybe == null and bit != v) return error.InconsistentSelector;
        for (x.origin, physical) |i, *dst| dst.* = formal[i];
    }
};

const Address = union(enum) { pin: usize, bit: usize };

const Audit = struct {
    index: []?usize,
    fixed: []u1,
    origin: []usize,
    visits: []u8,
    children: usize = 0,

    fn pair(a: *Audit, want: Address, actual: Address) !void {
        switch (want) {
            .pin => |pin| if (actual != .pin or actual.pin != pin) return error.InvalidPin,
            .bit => |i| {
                if (actual != .bit or i >= a.index.len or actual.bit >= a.origin.len) return error.InvalidAddress;
                const j = actual.bit;
                if (a.visits[i] == 0) {
                    if (a.origin[j] != math.maxInt(usize)) return error.RepeatedAddress;
                    a.index[i] = j;
                    a.origin[j] = i;
                } else if (a.visits[i] != 1 or a.index[i] != j) return error.InvalidPair;
                a.visits[i] += 1;
            },
        }
    }

    fn constant(a: *Audit, i: usize, v: u1) !void {
        if (i >= a.index.len or a.visits[i] != 0) return error.RepeatedAddress;
        a.visits[i] = 2;
        a.fixed[i] = v;
    }
};

const Point = struct {
    args: []Address,
    start: usize,
    prepared: tree.Prepared,
    kids: []const tree.Child,
    next: usize = 0,
    begin: usize = 0,

    fn consume(p: *Point, a: A, audit: *Audit, expected: tree.Prepared, input: []const Address, lim: tree.Limits) !void {
        if (p.next >= p.kids.len or input.len != expected.inputs) return error.InvalidFactor;
        const child = p.kids[p.next];
        if (child.root < p.begin or child.root >= p.prepared.tree.nodes.len - 1) return error.InvalidTree;
        const sub = try a.dupe(tree.Node, p.prepared.tree.nodes[p.begin .. child.root + 1]);
        defer a.free(sub);
        var lists: std.ArrayList([]tree.Child) = .empty;
        defer {
            for (lists.items) |l| a.free(l);
            lists.deinit(a);
        }
        for (sub) |*node| {
            if (node.body != .join) continue;
            try lists.ensureUnusedCapacity(a, 1);
            const children = try a.dupe(tree.Child, node.body.join.children);
            lists.appendAssumeCapacity(children);
            for (children) |*c| c.root = try math.sub(usize, c.root, p.begin);
            node.body.join.children = children;
        }
        var fresh = try (tree.Tree{ .nodes = sub }).prepare(a, lim);
        defer fresh.deinit();
        if (!std.mem.eql(u1, expected.header, fresh.header)) return error.IncorrectRecipe;
        var k: usize = 0;
        for (child.fields) |field| for (0..field.count) |j| {
            if (k >= input.len) return error.InvalidShape;
            const off = field.first + (j ^ field.shift);
            const actual: Address = switch (field.source) {
                .argument => p.args[off],
                .bound => .{ .bit = p.start + off },
                else => return error.InvalidAddress,
            };
            try audit.pair(input[k], actual);
            k += 1;
        };
        if (k != input.len) return error.WrongArity;
        p.next += 1;
        p.begin = child.root + 1;
        audit.children += 1;
    }
};

fn readPoints(mem: A, a: A, stage: f.Stage, view: g.View, settings: reports.Settings, lim: g.Limits) ![]Point {
    try view.validate(a, lim);
    if (view.sites.len != stage.summed.len or view.sites.len != settings.levels.len) return error.InvalidShape;
    const points = try mem.alloc(Point, view.sites.len);
    var start = view.shared;
    for (view.sites, points, stage.summed, settings.levels) |site, *p, summed, level| {
        const prep = view.recipes[site.recipe];
        var fresh = try prep.tree.prepare(a, lim.lookup);
        defer fresh.deinit();
        if (prep.inputs != fresh.inputs or !std.mem.eql(u1, prep.header, fresh.header)) return error.IncorrectRecipe;
        const top = prep.tree.nodes[prep.tree.nodes.len - 1];
        const kids: []const tree.Child = switch (top.body) {
            .leaf => |l| blk: {
                if (l.legs != 0 or l.copies != 1 or summed != 0 or l.data[0] != @as(i8, @intFromBool(level == 0))) return error.WrongConstant;
                break :blk &.{};
            },
            .join => |join| blk: {
                if (join.summed != summed or join.level != level) return error.InvalidLevel;
                break :blk join.children;
            },
        };
        p.* = .{ .args = try mem.alloc(Address, prep.inputs), .prepared = prep, .start = start, .kids = kids };
        start = try math.add(usize, start, summed);
        for (site.open, 0..) |pin, j| p.args[j] = .{ .pin = pin };
    }
    for (view.wires) |wire| {
        const e = wire.field;
        for (0..e.width) |i| {
            points[e.from].args[wire.send + i] = .{ .bit = wire.first + i };
            points[e.to].args[wire.receive + i] = .{ .bit = wire.first + i };
        }
    }
    return points;
}

fn inherited(mem: A, a: A, audit: *Audit, source: g.View, stage: f.Stage, points: []Point, lim: tree.Limits) !void {
    const inputs = try mem.alloc([]Address, source.sites.len);
    for (source.sites, inputs) |site, *args| {
        args.* = try mem.alloc(Address, source.recipes[site.recipe].inputs);
        for (site.open, 0..) |pin, j| args.*[j] = .{ .pin = pin };
    }
    for (source.wires) |wire| {
        const e = wire.field;
        for (0..e.width) |i| {
            inputs[e.from][wire.send + i] = .{ .bit = 2 * (wire.first + i) };
            inputs[e.to][wire.receive + i] = .{ .bit = 2 * (wire.first + i) + 1 };
        }
    }
    const p = stage.step.input.packing;
    for (source.sites, inputs, 0..) |site, args, i| {
        const recipe = source.recipes[site.recipe];
        const nodes = recipe.tree.nodes;
        if (args.len == 0 and nodes.len == 1 and nodes[0].body == .leaf and std.mem.allEqual(i8, nodes[0].body.leaf.data, 1)) continue;
        const dst = try p.image(.{ .base = i / source.lanes, .lane = i % source.lanes }, stage.step.decision.placement);
        try points[dst.base * p.shape.residual + dst.lane].consume(a, audit, recipe, args, lim);
    }
}

fn lookup(source: g.View, id: slots.Wire) !g.Wire {
    var lo: usize = 0;
    var hi = source.wires.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        const w = source.wires[mid];
        const lane = w.field.from % source.lanes;
        if (w.field.arc == id.arc and lane == id.lane) return w;
        if (w.field.arc < id.arc or (w.field.arc == id.arc and lane < id.lane)) lo = mid + 1 else hi = mid;
    }
    return error.FieldMismatch;
}

fn replacement(a: A, audit: *Audit, old: g.View, stage: f.Stage, b: m.Book, settings: reports.Settings, points: []Point, cfg: f.Config) !void {
    const step = stage.step;
    var offset = try math.mul(usize, 2, old.shared);
    if (settings.counts.len != step.records.len) return error.InvalidShape;
    for (step.records, step.input.widths, settings.counts, 0..) |record, v, counts, i| {
        const idx = record.menu_index orelse {
            if (counts.len != 0) return error.WrongHistogram;
            continue;
        };
        var o = try m.Occurrence.init(a, b, idx, v, counts, cfg.maps);
        defer o.deinit();
        if (!std.meta.eql(o.widths, step.rows[i].supply) or o.exponent != record.exponent) return error.WidthMismatch;
        const pos = try f.locations(step, i);
        var opts = m.Options{};
        var field: [8]usize = undefined;
        for (six.supply, o.widths, 0..) |edge, w, k| {
            field[k] = offset;
            const here = pos[edge.u] == pos[edge.v];
            opts.fixed[k] = here and o.orders.len == 1;
            if (opts.fixed[k]) for (o.orders[0].code, 0..) |bit, j| try audit.constant(offset + j, bit);
            offset = try math.add(usize, offset, w);
        }
        for (pos, 0..) |id, role| {
            const shape = try o.shape(role, opts);
            var expected = try o.compile(a, role, opts);
            defer expected.deinit();
            const args = try a.alloc(Address, shape.inputs);
            defer a.free(args);
            for (0..shape.demand) |k| {
                const src = try step.input.toSource(.{ .occurrence = i, .ab = role < 2, .bit = k });
                const w = try lookup(old, src.wire);
                const reversed = (try step.input.packing.locate(src.wire)).reverse;
                const side = (role % 2) ^ @as(usize, @intFromBool(reversed));
                args[k] = .{ .bit = 2 * (w.first + src.bit) + side };
            }
            for (shape.first, 0..) |start, k| {
                const first = start orelse continue;
                const hidden = if (opts.fixed[k]) o.selector else 0;
                for (hidden..o.widths[k]) |j| args[first + j - hidden] = .{ .bit = field[k] + j };
            }
            try points[id].consume(a, audit, expected.prepared, args, cfg.graph.lookup);
        }
    }
    if (offset != audit.index.len) return error.WidthMismatch;
}

/// Read a term (including a re-encoded level variant) against the
/// declared zero-level geometry, book and histogram. Input views must be
/// live for the call. The result retains no pointers into their storage.
pub fn issue(a: A, old: g.View, stage: f.Stage, view: g.View, b: m.Book, settings: reports.Settings, cfg: f.Config) !Trace {
    try old.validate(a, cfg.graph);
    try old.matches(a, stage.step.input.layout);
    const acc = stage.accounting;
    const active = try math.add(usize, acc.shared, try math.add(usize, acc.halves, acc.internal));
    const full = try math.add(usize, active, acc.fixed);
    if (view.shared != acc.shared or view.open != old.open or view.bases != stage.step.wiring.sites or
        view.lanes != stage.step.wiring.lanes or acc.halves != try math.mul(usize, old.shared, 2)) return error.InvalidShape;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const mem = arena.allocator();
    const points = try readPoints(mem, a, stage, view, settings, cfg.graph);
    const index = try a.alloc(?usize, full);
    errdefer a.free(index);
    @memset(index, null);
    const origin = try a.alloc(usize, active);
    errdefer a.free(origin);
    @memset(origin, math.maxInt(usize));
    const fixed = try a.alloc(u1, full);
    errdefer a.free(fixed);
    @memset(fixed, 0);
    const visits = try mem.alloc(u8, full);
    @memset(visits, 0);
    var audit = Audit{ .index = index, .fixed = fixed, .origin = origin, .visits = visits };
    try inherited(mem, a, &audit, old, stage, points, cfg.graph.lookup);
    try replacement(a, &audit, old, stage, b, settings, points, cfg);
    for (points) |pt| if (pt.next != pt.kids.len or pt.begin != pt.prepared.tree.nodes.len - 1) return error.UnexpectedFactor;
    for (visits) |n| if (n != 2) return error.UnpairedBit;
    const result = Trace{ .allocator = a, .index = index, .fixed = fixed, .origin = origin, .shared = acc.shared, .halves = acc.halves, .children = audit.children };
    try result.validate();
    return result;
}
