//! Value tables carried across the graph changes of Section 10.
//! Omit zero-width fields and retain the original arc numbers. A site
//! receives its open inputs first, then nonempty fields in arc order.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const tasks = @import("tasks.zig");
const tree = tasks.tree;
const truth = @import("task_truth.zig");
const energy = @import("energy.zig");

pub const Limits = struct {
    positions: usize = 1 << 20,
    open: usize = 1 << 20,
    shared: usize = 1 << 20,
    nodes: usize = 1 << 22,
    lookup: tree.Limits = .{ .key_bits = 1 << 20, .scratch_bits = 1 << 20, .operations = 1 << 40 },
};

/// Store the arena at a stable address because the prepared tables retain
/// an allocator. All wires, open maps and recipes are immutable views.
pub const Store = struct {
    parent: A,
    arena: *std.heap.ArenaAllocator,

    pub fn init(a: A) !Store {
        const p = try a.create(std.heap.ArenaAllocator);
        p.* = std.heap.ArenaAllocator.init(a);
        return .{ .parent = a, .arena = p };
    }
    pub fn mem(store: Store) A {
        return store.arena.allocator();
    }
    pub fn deinit(store: *Store) void {
        store.arena.deinit();
        store.parent.destroy(store.arena);
        store.* = undefined;
    }
};

pub const Field = struct {
    arc: usize,
    /// Flattened position indices, base-major then lane.
    from: usize,
    to: usize,
    width: usize,
};
pub const Wire = struct {
    field: Field,
    first: usize,
    /// Start of this field in each of the two sets of local arguments.
    send: usize,
    receive: usize,
};
pub const Site = struct {
    open: []const usize,
    recipe: usize,
};

pub const View = struct {
    bases: usize,
    lanes: usize,
    degree: usize,
    sites: []const Site,
    recipes: []const tree.Prepared,
    wires: []const Wire,
    open: usize,
    shared: usize,
    work: u128,

    /// A graph with omitted zeros must preserve the same occupied
    /// fields, including shifts and source order, at the next stage.
    pub fn matches(g: View, a: A, old: energy.Layout) !void {
        if (g.bases != old.bases or g.lanes != old.lanes or g.degree != try old.degree()) return error.InvalidShape;
        var loads = try old.loads(a, 0);
        defer loads.deinit();
        if (loads.width != g.shared) return error.WidthMismatch;
        var i: usize = 0;
        for (old.arcs, 0..) |edge, j| for (edge.widths, 0..) |width, lane| {
            if (width == 0) continue;
            const expected = Field{ .arc = j, .from = edge.from * old.lanes + lane, .to = edge.to * old.lanes + (lane ^ edge.shift), .width = width };
            if (i >= g.wires.len or !std.meta.eql(g.wires[i].field, expected)) return error.FieldMismatch;
            i += 1;
        };
        if (g.wires.len != i) return error.FieldMismatch;
    }

    pub fn validate(g: View, a: A, limits: Limits) !void {
        var scratch = std.heap.ArenaAllocator.init(a);
        defer scratch.deinit();
        const mem = scratch.allocator();
        var list: std.ArrayList(Field) = .empty;
        if (g.wires.len > limits.shared) return error.TrafficLimit;
        for (g.wires) |w| try list.append(mem, w.field);
        const fresh = try assemble(mem, g.bases, g.lanes, g.degree, g.sites, g.recipes, list.items, limits);
        if (g.open != fresh.open or g.shared != fresh.shared or g.work != fresh.work) return error.IncorrectReport;
        for (fresh.wires, g.wires) |x, y| if (!std.meta.eql(x, y)) return error.FieldMismatch;
    }

    pub fn evaluate(g: View, a: A, open: []const u1, shared: []const u1) !i8 {
        if (open.len != g.open or shared.len != g.shared) return error.InvalidShape;
        var ctx = try Run.init(a, g, open);
        defer ctx.deinit();
        return ctx.apply(g, shared);
    }

    pub fn contract(g: View, a: A, open: []const u1, limit: u128) !tasks.Result {
        if (open.len != g.open) return error.InvalidShape;
        if (g.shared >= 127) return error.OperationBudgetExceeded;
        const count = @as(u128, 1) << @intCast(g.shared);
        if (g.work > limit / count) return error.OperationBudgetExceeded;
        var ctx = try Run.init(a, g, open);
        defer ctx.deinit();
        const shared = try a.alloc(u1, g.shared);
        defer a.free(shared);
        var result = tasks.Result{ .assignments = count, .work = g.work * count };
        var i: u128 = 0;
        while (i < count) : (i += 1) {
            for (shared, 0..) |*b, j| b.* = @truncate(i >> @intCast(j));
            const sign = try ctx.apply(g, shared);
            result.value += sign;
            result.surviving += @abs(sign);
        }
        return result;
    }

    /// positions[i].open is the physical-to-logical map used for inherited
    /// arguments. The result is its inverse in base, leg, lane, bit order.
    pub fn grouped(g: View, a: A, w: usize) !Grouped {
        if (!math.isPowerOfTwo(w)) return error.InvalidShape;
        const legs = try a.alloc(usize, g.bases);
        errdefer a.free(legs);
        const sites = try a.alloc(usize, g.sites.len);
        errdefer a.free(sites);
        const external = try a.alloc(usize, g.open);
        errdefer a.free(external);
        var start: usize = 0;
        for (legs, 0..) |*v, i| {
            const size = g.sites[i * g.lanes].open.len;
            if (size % w != 0) return error.PartialGroup;
            v.* = size / w;
            for (0..g.lanes) |j| {
                const id = i * g.lanes + j;
                const pos = g.sites[id];
                if (pos.open.len != size) return error.InconsistentLegs;
                sites[id] = pos.recipe;
                for (pos.open, 0..) |logical, k| external[logical] = start + ((k / w) * g.lanes + j) * w + k % w;
            }
            start += size * g.lanes;
        }
        return .{ .allocator = a, .legs = legs, .sites = sites, .external = external, .w = w, .recipes = g.recipes };
    }
};

pub const Grouped = struct {
    allocator: A,
    legs: []usize,
    sites: []usize,
    external: []usize,
    w: usize,
    recipes: []const tree.Prepared,

    pub fn deinit(g: *Grouped) void {
        g.allocator.free(g.legs);
        g.allocator.free(g.sites);
        g.allocator.free(g.external);
        g.* = undefined;
    }
    pub fn input(g: Grouped) tasks.grouped.Input {
        return .{ .w = g.w, .legs = g.legs, .sites = g.sites, .recipes = g.recipes };
    }
};

/// Reuse local input buffers and evaluation stacks for a full contraction.
const Run = struct {
    arena: std.heap.ArenaAllocator,
    args: [][]u1,
    scratch: std.heap.ArenaAllocator,

    fn init(a: A, g: View, open: []const u1) !Run {
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        const mem = arena.allocator();
        const args = try mem.alloc([]u1, g.sites.len);
        const data = try mem.alloc(u1, try math.add(usize, g.open, try math.mul(usize, g.shared, 2)));
        var next: usize = 0;
        for (g.sites, args) |pos, *row| {
            const n = g.recipes[pos.recipe].inputs;
            row.* = data[next..][0..n];
            next += n;
            for (pos.open, 0..) |p, j| row.*[j] = open[p];
        }
        return .{ .arena = arena, .args = args, .scratch = std.heap.ArenaAllocator.init(a) };
    }
    fn deinit(r: *Run) void {
        r.scratch.deinit();
        r.arena.deinit();
        r.* = undefined;
    }
    fn apply(r: *Run, g: View, shared: []const u1) !i8 {
        for (g.wires) |w| {
            const f = w.field;
            const x = shared[w.first..][0..f.width];
            @memcpy(r.args[f.from][w.send..][0..f.width], x);
            @memcpy(r.args[f.to][w.receive..][0..f.width], x);
        }
        var sign: i8 = 1;
        for (g.sites, r.args) |s, x| {
            _ = r.scratch.reset(.retain_capacity);
            sign *= try g.recipes[s.recipe].evaluate(r.scratch.allocator(), x);
            if (sign == 0) break;
        }
        return sign;
    }
};

pub const Graph = struct {
    store: Store,
    view: View,
    pub fn deinit(g: *Graph) void {
        g.store.deinit();
        g.* = undefined;
    }
};

/// Check both endpoints in one pass. Each site has a contiguous block of
/// open arguments followed by exactly its incident occupied fields.
pub fn assemble(mem: A, bases: usize, lanes: usize, degree: usize, sites: []const Site, recipes: []const tree.Prepared, fields: []const Field, limits: Limits) !View {
    if (bases < 2 or !math.isPowerOfTwo(lanes) or !math.isPowerOfTwo(degree) or sites.len != try math.mul(usize, bases, lanes)) return error.InvalidShape;
    const extent = try math.mul(usize, bases, degree);
    if (sites.len > limits.positions) return error.PositionLimit;
    if (fields.len > limits.shared) return error.TrafficLimit;
    var remaining = limits.nodes;
    for (recipes) |r| {
        if (r.tree.nodes.len > remaining) return error.NodeLimit;
        remaining -= r.tree.nodes.len;
        if (r.keyBits() > limits.lookup.key_bits or r.scratch_bits > limits.lookup.scratch_bits or r.cost() > limits.lookup.operations) return error.RecipeLimit;
    }
    const cursor = try mem.alloc(usize, sites.len);
    var open: usize = 0;
    for (sites, cursor) |site, *offset| {
        if (site.recipe >= recipes.len) return error.InvalidRecipe;
        if (site.open.len > limits.open - open) return error.OpenLimit;
        offset.* = site.open.len;
        open += site.open.len;
    }
    const seen = try mem.alloc(bool, open);
    @memset(seen, false);
    for (sites) |site| for (site.open) |v| {
        if (v >= open or seen[v]) return error.InvalidPin;
        seen[v] = true;
    };
    const wires = try mem.alloc(Wire, fields.len);
    const used = try mem.alloc([2]usize, bases);
    @memset(used, .{ 0, 0 });
    var shared: usize = 0;
    for (fields, wires, 0..) |f, *wire, i| {
        if (f.width == 0 or f.arc >= extent or f.from >= sites.len or f.to >= sites.len or f.from / lanes == f.to / lanes) return error.InvalidArc;
        if (f.width > limits.shared - shared) return error.TrafficLimit;
        if (i != 0 and fields[i - 1].arc == f.arc) {
            const last = fields[i - 1];
            if (last.from / lanes != f.from / lanes or last.to / lanes != f.to / lanes or last.from >= f.from or
                last.from ^ last.to != f.from ^ f.to) return error.FieldMismatch;
        } else {
            if (i != 0 and fields[i - 1].arc > f.arc) return error.InvalidOrder;
            used[f.from / lanes][0] += 1;
            used[f.to / lanes][1] += 1;
            if (used[f.from / lanes][0] > degree or used[f.to / lanes][1] > degree) return error.InvalidDegree;
        }
        wire.* = .{ .field = f, .first = shared, .send = cursor[f.from], .receive = cursor[f.to] };
        for ([_]usize{ f.from, f.to }) |j| cursor[j] = try math.add(usize, cursor[j], f.width);
        shared += f.width;
    }
    var work: u128 = 0;
    for (sites, cursor) |s, n| {
        const recipe = recipes[s.recipe];
        if (n != recipe.inputs) return error.WrongArity;
        work = try math.add(u128, work, try math.add(u128, recipe.cost(), @as(u128, n) + 1));
    }
    return .{ .bases = bases, .lanes = lanes, .degree = degree, .sites = sites, .recipes = recipes, .wires = wires, .open = open, .shared = shared, .work = work };
}

pub const Input = tasks.grouped.Input;

/// Initial pin order is base, leg, lane, bit. Supply tables may be
/// shared by any number of positions. No caller-owned buffer is retained.
pub fn fromLayout(a: A, old: energy.Layout, input: Input, limits: Limits) !Graph {
    const degree = try old.degree();
    const n = try math.mul(usize, old.bases, old.lanes);
    if (n > limits.positions) return error.PositionLimit;
    if (input.legs.len != old.bases or input.sites.len != n or !math.isPowerOfTwo(input.w)) return error.InvalidShape;
    var loads = try old.loads(a, 0);
    defer loads.deinit();
    if (loads.width > limits.shared) return error.TrafficLimit;
    var store = try Store.init(a);
    errdefer store.deinit();
    const mem = store.mem();
    const sites = try mem.alloc(Site, n);
    if (input.recipes.len > limits.nodes) return error.NodeLimit;
    const recipes = try mem.alloc(tree.Prepared, input.recipes.len);
    var nodes = limits.nodes;
    for (input.recipes, recipes) |src, *out| {
        var b = truth.Builder{ .mem = mem, .max_nodes = nodes };
        _ = try b.append(src);
        nodes -= b.nodes.items.len;
        out.* = try (try b.finish()).prepare(mem, limits.lookup);
    }
    var start: usize = 0;
    for (input.legs, 0..) |legs, base| {
        const row = try math.mul(usize, legs, input.w);
        const size = try math.mul(usize, row, old.lanes);
        if (size > limits.open - start) return error.OpenLimit;
        const ids = try mem.alloc(usize, size);
        for (0..old.lanes) |lane| {
            const pins = ids[lane * row ..][0..row];
            for (pins, 0..) |*v, k| v.* = start + ((k / input.w) * old.lanes + lane) * input.w + k % input.w;
            const i = base * old.lanes + lane;
            sites[i] = .{ .open = pins, .recipe = input.sites[i] };
        }
        start += size;
    }
    var fields: std.ArrayList(Field) = .empty;
    for (old.arcs, 0..) |edge, i| for (edge.widths, 0..) |width, lane| {
        if (width > 0) try fields.append(mem, .{ .arc = i, .from = edge.from * old.lanes + lane, .to = edge.to * old.lanes + (lane ^ edge.shift), .width = width });
    };
    return .{ .store = store, .view = try assemble(mem, old.bases, old.lanes, degree, sites, recipes, fields.items, limits) };
}

const pair = energy.Layout{ .bases = 2, .lanes = 2, .arcs = &.{
    .{ .from = 0, .to = 1, .shift = 1, .widths = &.{ 1, 0 } },
    .{ .from = 1, .to = 0, .shift = 1, .widths = &.{ 0, 1 } },
} };

fn trial(a: A) !void {
    var x = try truth.compile(a, 3, &.{ 1, 0, 0, 0, 0, 0, 0, -1 }, .{ .key_bits = 128, .scratch_bits = 32, .operations = 100 });
    defer x.deinit();
    var z = try truth.compile(a, 1, &.{ 1, -1 }, .{ .key_bits = 128, .scratch_bits = 32, .operations = 100 });
    defer z.deinit();
    var g = try fromLayout(a, pair, .{ .legs = &.{ 1, 1 }, .sites = &.{ 0, 1, 1, 0 }, .recipes = &.{ x.prepared, z.prepared } }, .{});
    defer g.deinit();
    try g.view.validate(a, .{});
    try g.view.matches(a, pair);
    var groups = try g.view.grouped(a, 1);
    defer groups.deinit();
    try t.expectEqualSlices(usize, &.{ 0, 1, 2, 3 }, groups.external);
    try t.expectEqual(2, g.view.shared);
    try t.expectEqual(-1, try g.view.evaluate(a, &.{ 1, 1, 0, 1 }, &.{ 1, 1 }));
    const r = try g.view.contract(a, &.{ 1, 1, 0, 1 }, 1000);
    try t.expectEqual(-1, r.value);
    try t.expectEqual(1, r.surviving);
    try t.expectEqual(0, (try g.view.contract(a, &.{ 1, 1, 0, 0 }, 1000)).value);
}

test "sparse fields preserve input order, signs and the incoming XOR lane" {
    try t.checkAllAllocationFailures(t.allocator, trial, .{});
}
