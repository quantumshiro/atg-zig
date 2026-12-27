//! Complete a sparse directed multigraph to a regular one without
//! self-loops. Preserve the order of all occupied fields, including
//! parallel arcs and their XOR shifts, and charge the actual degree.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const graph = @import("factor_graph.zig");
const energy = @import("energy.zig");

pub const Stub = struct { from: usize, to: usize };
pub const Options = struct {
    /// Degree zero chooses the smallest feasible power of two.
    degree: usize = 0,
    minimum: usize = 2,
    max_arcs: usize = 1 << 20,
    max_fields: usize = 1 << 24,
    graph: graph.Limits = .{},
};

pub const Padding = struct {
    allocator: A,
    degree: usize,
    rotation: usize,
    extra: []Stub,

    pub fn deinit(p: *Padding) void {
        p.allocator.free(p.extra);
        p.* = undefined;
    }
};

const Counts = struct { out: usize = 0, in: usize = 0 };

/// At each vertex let a,b be outgoing and incoming deficits, and R
/// their common total. A loop-free completion exists exactly when
/// a + b <= R everywhere. Sorting the two port lists by vertex and
/// rotating one of them achieves this without a matching search.
pub fn complete(a: A, bases: usize, used: []const Stub, opts: Options) !Padding {
    if (bases < 2 or !math.isPowerOfTwo(opts.minimum)) return error.InvalidShape;
    if (opts.degree != 0 and (!math.isPowerOfTwo(opts.degree) or opts.degree < opts.minimum)) return error.InvalidDegree;
    if (bases > opts.max_arcs or used.len > opts.max_arcs) return error.ArcLimit;
    const counts = try a.alloc(Counts, bases);
    defer a.free(counts);
    @memset(counts, .{});
    var peak = opts.minimum;
    for (used) |edge| {
        if (edge.from >= bases or edge.to >= bases or edge.from == edge.to) return error.InvalidArc;
        counts[edge.from].out += 1;
        counts[edge.to].in += 1;
        peak = @max(peak, counts[edge.from].out, counts[edge.to].in);
    }
    var d = if (opts.degree != 0) opts.degree else try math.ceilPowerOfTwo(usize, peak);
    if (d < peak) return error.InvalidDegree;
    const total = while (true) {
        if (d > opts.max_arcs / bases) return error.ArcLimit;
        const n = bases * d - used.len;
        for (counts) |v| {
            if ((d - v.out) + (d - v.in) > n) break;
        } else break n;
        if (opts.degree != 0) return error.InfeasibleDegree;
        d = try math.mul(usize, d, 2);
    };
    const out = try a.alloc(Stub, total);
    errdefer a.free(out);
    var start: usize = 0;
    var end: usize = 0;
    var rotation: usize = 0;
    for (counts) |v| {
        end += d - v.in;
        rotation = @max(rotation, end -| start);
        start += d - v.out;
    }
    // Match output slot i to input slot (i+rotation) mod total.
    // Place the destinations into the inverse rotation to avoid
    // overflowing i+rotation for a very large port list.
    var next: usize = 0;
    var dest: usize = if (rotation == 0) 0 else total - rotation;
    for (counts, 0..) |v, k| {
        for (0..d - v.out) |_| {
            out[next].from = k;
            next += 1;
        }
        for (0..d - v.in) |_| {
            out[dest].to = k;
            dest += 1;
            if (dest == total) dest = 0;
        }
    }
    for (out) |u| if (u.from == u.to) return error.InvalidCompletion;
    return .{ .allocator = a, .degree = d, .rotation = rotation, .extra = out };
}

pub const Regular = struct {
    store: graph.Store,
    /// The recipes and pin lists are borrowed from the source view.
    view: graph.View,
    layout: energy.Layout,
    /// Ordered original arc ids for the active prefix of layout.arcs.
    origin: []const usize,
    prior: u512,
    current: u512,
    rotation: usize,

    pub fn deinit(r: *Regular) void {
        r.store.deinit();
        r.* = undefined;
    }

    /// Certify preservation of all argument and message addresses
    /// without materializing the empty slots of the old layout.
    pub fn verify(r: Regular, a: A, old: graph.View, limits: graph.Limits) !void {
        try old.validate(a, limits);
        const g = r.view;
        try g.validate(a, limits);
        try g.matches(a, r.layout);
        if (old.bases != g.bases or old.lanes != g.lanes or old.wires.len != g.wires.len or
            old.shared != g.shared or old.open != g.open or old.work != g.work or r.origin.len > r.layout.arcs.len) return error.InvalidShape;
        for (g.sites, old.sites) |v, u| {
            if (!std.mem.eql(usize, v.open, u.open)) return error.InvalidPin;
            if (!std.mem.eql(u1, g.recipes[v.recipe].header, old.recipes[u.recipe].header)) return error.InvalidRecipe;
        }
        var seen: usize = 0;
        var square: u256 = 0;
        for (g.wires, old.wires) |v, u| {
            if (v.field.arc >= r.origin.len or r.origin[v.field.arc] != u.field.arc) return error.InvalidArc;
            if (v.field.arc == seen) seen += 1;
            var w = v;
            w.field.arc = u.field.arc;
            if (!std.meta.eql(w, u)) return error.FieldMismatch;
            square += @as(u256, u.field.width) * u.field.width;
        }
        if (seen != r.origin.len) return error.InvalidArc;
        const s = @as(u512, square) * g.sites.len;
        if (r.prior != s * old.degree or r.current != s * g.degree) return error.IncorrectEnergy;
    }
};

/// A finite normalization for reusing a sparse graph as a fresh layout.
/// It changes the degree used for the next grouping and its energy.
pub fn regularize(a: A, old: graph.View, opts: Options) !Regular {
    try old.validate(a, opts.graph);
    var store = try graph.Store.init(a);
    errdefer store.deinit();
    const mem = store.mem();
    var pairs: std.ArrayList(Stub) = .empty;
    defer pairs.deinit(a);
    var origin: std.ArrayList(usize) = .empty;
    const fields = try mem.alloc(graph.Field, old.wires.len);
    var square: u256 = 0;
    for (old.wires, fields) |w, *dst| {
        const f = w.field;
        if (origin.items.len == 0 or origin.getLast() != f.arc) {
            if (pairs.items.len >= opts.max_arcs) return error.ArcLimit;
            try origin.append(mem, f.arc);
            try pairs.append(a, .{ .from = f.from / old.lanes, .to = f.to / old.lanes });
        }
        dst.* = f;
        dst.arc = origin.items.len - 1;
        square += @as(u256, f.width) * f.width;
    }
    var pad = try complete(a, old.bases, pairs.items, opts);
    defer pad.deinit();
    const n = old.bases * pad.degree;
    if (n > opts.max_fields / old.lanes) return error.FieldLimit;
    const arcs = try mem.alloc(energy.Arc, n);
    var widths: []usize = &.{};
    for (fields, 0..) |f, i| {
        if (i == 0 or f.arc != fields[i - 1].arc) {
            widths = try mem.alloc(usize, old.lanes);
            @memset(widths, 0);
            arcs[f.arc] = .{ .from = f.from / old.lanes, .to = f.to / old.lanes, .shift = (f.from ^ f.to) % old.lanes, .widths = widths };
        }
        widths[f.from % old.lanes] = f.width;
    }
    const empty = try mem.alloc(usize, old.lanes);
    @memset(empty, 0);
    for (arcs[pairs.items.len..], pad.extra) |*v, p| v.* = .{ .from = p.from, .to = p.to, .shift = 0, .widths = empty };
    const layout = energy.Layout{ .bases = old.bases, .lanes = old.lanes, .arcs = arcs };
    const view = try graph.assemble(mem, old.bases, old.lanes, pad.degree, old.sites, old.recipes, fields, opts.graph);
    const s = @as(u512, square) * old.sites.len;
    const result = Regular{ .store = store, .view = view, .layout = layout, .origin = origin.items, .prior = s * old.degree, .current = s * pad.degree, .rotation = pad.rotation };
    try result.verify(a, old, opts.graph);
    return result;
}

fn verifyCompletion(bases: usize, stubs: []const Stub, d: usize) !void {
    var c = try complete(t.allocator, bases, stubs, .{});
    defer c.deinit();
    try t.expectEqual(d, c.degree);
    const counts = try t.allocator.alloc(Counts, bases);
    defer t.allocator.free(counts);
    @memset(counts, .{});
    for ([_][]const Stub{ stubs, c.extra }) |arcs| for (arcs) |e| {
        try t.expect(e.to != e.from);
        counts[e.from].out += 1;
        counts[e.to].in += 1;
    };
    for (counts) |v| try t.expectEqual(Counts{ .out = d, .in = d }, v);
}

test "a tight isolated base forces a larger degree" {
    const stubs = [_]Stub{ .{ .from = 0, .to = 1 }, .{ .from = 0, .to = 1 }, .{ .from = 1, .to = 0 }, .{ .from = 1, .to = 0 } };
    try verifyCompletion(2, &stubs, 2);
    try verifyCompletion(3, &stubs, 4);
    try verifyCompletion(4, &stubs, 2);
    try verifyCompletion(6, &.{}, 2);
    try t.expectError(error.InfeasibleDegree, complete(t.allocator, 3, &stubs, .{ .degree = 2 }));
    try t.expectError(error.ArcLimit, complete(t.allocator, 3, &stubs, .{ .max_arcs = 11 }));
    try t.expectError(error.InvalidArc, complete(t.allocator, 3, &.{.{ .from = 1, .to = 1 }}, .{}));
}

test "all directed three-vertex multiplicities up to two" {
    var table: [12]Stub = undefined;
    for (0..729) |code| {
        var x = code;
        var counts: [3]Counts = @splat(.{});
        var used: usize = 0;
        for (0..3) |i| for (0..3) |j| {
            if (i == j) continue;
            for (0..x % 3) |_| {
                table[used] = .{ .from = i, .to = j };
                counts[i].out += 1;
                counts[j].in += 1;
                used += 1;
            }
            x /= 3;
        };
        var d: usize = 2;
        while (true) : (d *= 2) {
            for (counts) |v| {
                if (d < v.in or d < v.out or 3 * d < used + 2 * d - v.in - v.out) break;
            } else break;
        }
        try verifyCompletion(3, table[0..used], d);
    }
}

fn trial(a: A, old: graph.View) !void {
    var r = try regularize(a, old, .{});
    defer r.deinit();
    try t.expectEqualSlices(usize, &.{ 17, 49000 }, r.origin);
    try t.expectEqual(2, r.view.degree);
    try t.expectEqual(1, r.layout.arcs[0].shift);
    try t.expectEqual(1, r.layout.arcs[1].shift);
    try t.expectEqual(0, r.layout.arcs[0].widths[1]);
    try t.expectEqual(1, r.layout.arcs[1].widths[1]);
    try t.expectEqual(r.prior, r.current * 16384);
    const x = try r.view.contract(a, &.{}, 1 << 20);
    try t.expectEqual(4, x.value);
    try t.expectEqual(4, x.surviving);
}

test "two occupied arcs out of 65536 preserve local argument order and values" {
    const a = t.allocator;
    var unit = try @import("task_truth.zig").compile(a, 0, &.{1}, (graph.Limits{}).lookup);
    defer unit.deinit();
    var f = try @import("task_truth.zig").compile(a, 2, &.{ 1, -1, -1, 1 }, (graph.Limits{}).lookup);
    defer f.deinit();
    var store = try graph.Store.init(a);
    defer store.deinit();
    const cells = [_]graph.Site{ .{ .open = &.{}, .recipe = 1 }, .{ .open = &.{}, .recipe = 0 } };
    const v = try graph.assemble(store.mem(), 2, 2, 32768, &.{ cells[0], cells[1], cells[1], cells[0] }, &.{ unit.prepared, f.prepared }, &.{
        .{ .arc = 17, .from = 0, .to = 3, .width = 1 },
        .{ .arc = 49000, .from = 3, .to = 0, .width = 1 },
    }, .{});
    try t.checkAllAllocationFailures(a, trial, .{v});
    var c = try regularize(a, v, .{});
    defer c.deinit();
    c.prior += 1;
    try t.expectError(error.IncorrectEnergy, c.verify(a, v, .{}));
}
