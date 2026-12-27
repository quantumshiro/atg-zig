//! Equation (15.1) on a supplied finite controller and an accelerated
//! family. This also checks the main graph's internal sum over w and
//! the final subtraction of (15.2), with signed sparse dyadics.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const plans = @import("feedback_plan.zig");
const execution = @import("feedback_execution.zig");
const side = @import("feedback_side.zig");
const Sum = @import("wide.zig").Sum;
const change = @import("stage_descent_change.zig");
const cost = @import("stage_descent_cost.zig");
const run = @import("stage_descent_run.zig");
const machine = @import("stage_descent_machine.zig");

pub const Branch = struct {
    /// The output interval reads this input interval. Empty means identity.
    order: []const usize = &.{},
    /// One nonrail slice for each w, in binary order.
    slice: []const usize,
};

pub const Family = struct {
    /// Every slice consists of all 4^E rail coordinates.
    original: []const Sum,
    shortened: []const Sum,
    /// One signed integer table per accelerator descriptor, unweighted.
    settings: []const []const Sum,
    difference: run.Difference,
    denominator: i64,

    pub fn fromStage(r: machine.Report, settings: []const []const Sum) Family {
        return .{ .original = r.original.data, .shortened = r.acceleration.target, .settings = settings, .difference = r.acceleration.diff, .denominator = r.acceleration.stats.denominator };
    }
};

pub const Limits = struct {
    model: plans.Limits = .{},
    axes: usize = 1,
    quantum: usize = 1,
    lambda: usize = 128,
};

fn shift(x: usize, b: Branch, e: usize, q: usize) usize {
    if (b.order.len == 0) return x;
    const mask = (@as(usize, 1) << @intCast(2 * q)) - 1;
    var y: usize = 0;
    for (b.order) |i| y = (y << @intCast(2 * q)) | ((x >> @intCast(2 * (e - q * (i + 1)))) & mask);
    return y;
}

fn branches(a: A, m: plans.Model, labels: []const Branch, b: Limits, slices: usize) !usize {
    if (labels.len != m.catalog.selectors.len or b.quantum == 0 or !math.isPowerOfTwo(b.quantum) or
        b.axes == 0 or m.rails % b.axes != 0 or (m.rails / b.axes) % b.quantum != 0) return error.InvalidShape;
    const n = m.rails / b.quantum;
    const seen = try a.alloc(bool, n);
    defer a.free(seen);
    const per_axis = n / b.axes;
    var tickets: usize = 0;
    for (labels) |v| {
        if (v.order.len != 0) {
            if (v.order.len != n) return error.InvalidShape;
            @memset(seen, false);
            for (v.order, 0..) |x, j| {
                if (x >= n or x / per_axis != j / per_axis or seen[x]) return error.InvalidAssignment;
                seen[x] = true;
            }
        }
        if (v.slice.len == 0 or !math.isPowerOfTwo(v.slice.len)) return error.InvalidWord;
        const ell: usize = math.log2_int(usize, v.slice.len);
        if (ell > b.lambda or ell % b.quantum != 0) return error.MessageCapacity;
        for (v.slice) |i| if (i >= slices) return error.InvalidPin;
        tickets = try math.add(usize, tickets, v.slice.len);
    }
    return tickets;
}

pub const Price = struct {
    original: cost.Price,
    projected: cost.Price,
    tickets: usize,
    upper: usize,
    margin: usize,

    /// The original and projected covers must certify a genuine gap,
    /// and at least half the original margin must survive.
    pub fn cheap(p: Price) !void {
        if (p.original.margin == 0 or 2 * p.margin < p.original.margin) return error.NoStrictSaving;
    }
};

pub const Result = struct {
    arena: std.heap.ArenaAllocator,
    z: []Sum,
    zhat: []Sum,
    difference: run.Difference,
    denominator: i64,
    price: Price,
    operations: u128,

    pub fn deinit(r: *Result) void {
        r.arena.deinit();
        r.* = undefined;
    }
    pub fn verify(r: Result, a: A, m: plans.Model, inputs: Family, labels: []const Branch, b: Limits) !void {
        var t = try project(a, m, inputs, labels, b);
        defer t.deinit();
        if (!std.meta.eql(r.price, t.price) or r.denominator != t.denominator or r.operations != t.operations or
            !try change.equal(a, r.z, t.z) or !try change.equal(a, r.zhat, t.zhat)) return error.InvalidProjection;
        inline for (.{ "correction", "high", "low" }) |key|
            if (!try change.equal(a, @field(r.difference, key), @field(t.difference, key))) return error.InvalidProjection;
    }
};

fn debit(left: *u128, x: u128) !void {
    if (x > left.*) return error.OperationBudgetExceeded;
    left.* -= x;
}

pub fn project(a: A, m: plans.Model, f: Family, labels: []const Branch, b: Limits) !Result {
    try m.check(a, b.model);
    const n = try m.coordinates();
    const E: i64 = @intCast(m.rails);
    const catalog = m.catalog;
    if (f.denominator < 0 or f.original.len == 0 or f.original.len % n != 0 or f.original.len != f.shortened.len or
        f.settings.len != catalog.descriptors.len) return error.InvalidShape;
    const tickets = try branches(a, m, labels, b, f.original.len / n);
    const k: usize = math.log2_int_ceil(usize, @max(tickets, 1));
    if (k > 800 * m.rails) return error.PrecisionLoss;
    var left = b.model.operations;
    try debit(&left, @as(u128, f.original.len) * (1 + @as(u128, f.settings.len)));
    const visits = @as(u128, n) * tickets;
    try debit(&left, visits);
    if (visits > 0 and f.settings.len > left / visits) return error.OperationBudgetExceeded;
    try debit(&left, visits * f.settings.len);
    try f.difference.check(a, f.original, f.shortened, 1000 * E, f.denominator);
    for (f.settings) |v| if (v.len != f.original.len) return error.InvalidShape;
    for (f.shortened, 0..) |want, i| {
        var sum = Sum{};
        defer sum.deinit(a);
        for (f.settings, catalog.descriptors) |v, t| {
            try v[i].validate();
            if (!v[i].divisible(0)) return error.NonIntegral;
            try sum.appendShifted(a, v[i], t.exponent, false);
        }
        if (!try sum.eql(a, want)) return error.InvalidAccelerator;
    }
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    const mem = arena.allocator();
    const z = try change.zeros(mem, n);
    const zhat = try change.zeros(mem, n);
    const correction = try change.zeros(mem, n);
    const high = try change.zeros(mem, n);
    const low = try change.zeros(mem, n);
    var graph = try m.graph.contractWideBudget(a, false, &left);
    defer graph.deinit();
    const index = try plans.Index.build(mem, m);
    // Compare the main graph before summing selectors or shifts. Pairs
    // with the same pin tuple must each pass this check.
    for (index.pairs) |entry| {
        const d = labels[entry.old.selector];
        const term = f.settings[entry.old.descriptor];
        for (0..n) |x| {
            var sum = Sum{};
            defer sum.deinit(a);
            const y = shift(x, d, m.rails, b.quantum);
            for (d.slice) |u| try sum.append(a, term[u * n + y], false);
            if (!try sum.eql(a, graph.data[x * index.pins + entry.pin])) return error.InvalidInternalSum;
        }
    }
    for (labels, catalog.selectors) |d, t| {
        for (0..n) |x| {
            const y = shift(x, d, m.rails, b.quantum);
            for (d.slice) |u| {
                const i = u * n + y;
                try z[x].appendShifted(mem, f.original[i], t.exponent, false);
                try zhat[x].appendShifted(mem, f.shortened[i], t.exponent, false);
                try correction[x].appendShifted(mem, f.difference.correction[i], t.exponent, false);
                try high[x].appendShifted(mem, f.difference.high[i], t.exponent, false);
                try low[x].appendShifted(mem, f.difference.low[i], t.exponent, false);
            }
        }
    }
    const denom = try math.add(i64, f.denominator, 100 * E);
    const diff = run.Difference{ .correction = correction, .high = high, .low = low };
    try diff.check(a, z, zhat, 100 * E, denom);
    var base = try cost.cover(a, .{ .rails = m.rails, .axes = b.axes, .denominator = f.denominator }, f.difference.correction);
    defer base.deinit();
    var out = try cost.cover(a, .{ .rails = m.rails, .axes = b.axes, .denominator = denom }, correction);
    defer out.deinit();
    // Either use the new cover directly or concatenate the per-ticket
    // covers after applying the local terminal permutations.
    const upper = @min(out.cost.upper, base.cost.upper + (4 * b.axes - 2) * k);
    const price = Price{ .original = base.cost, .projected = out.cost, .tickets = tickets, .upper = upper, .margin = 2 * m.rails -| upper };
    return .{ .arena = arena, .z = z, .zhat = zhat, .difference = diff, .denominator = denom, .price = price, .operations = b.model.operations - left };
}

pub const Identity = struct {
    arena: std.heap.ArenaAllocator,
    high: []Sum,
    low: []Sum,
    denominator: i64,
    margin: usize,

    pub fn deinit(x: *Identity) void {
        x.arena.deinit();
        x.* = undefined;
    }
};

/// Check I − C at (20E,18E) on exactly the same original rails.
/// The separate price check is essential. Exact identity recovery by
/// itself does not imply a strict saving on the identity.
pub fn recover(a: A, rails: usize, x: Result, y: execution.Report) !Identity {
    if (!y.stats.self_applied) return error.InvalidSelfImage;
    try y.identity(a, rails);
    if (!try change.equal(a, x.z, y.z) or !try change.equal(a, x.zhat, y.comparison.zhat)) return error.UnrelatedController;
    const e: i64 = @intCast(rails);
    try x.difference.check(a, x.z, x.zhat, 100 * e, x.denominator);
    const n = x.z.len;
    if (y.comparison.high.len != n or y.comparison.low.len != n) return error.InvalidShape;
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    const mem = arena.allocator();
    const high = try change.zeros(mem, n);
    const low = try change.zeros(mem, n);
    const diagonal = @import("controller.zig").diagonal;
    for (0..n) |i| {
        const g = y.comparison.high[i];
        const l = y.comparison.low[i];
        try g.validate();
        try l.validate();
        if (!g.divisible(20 * e) or !try l.small(a, 19 * e)) return error.CompressionMismatch;
        try high[i].append(mem, x.difference.high[i], false);
        try low[i].append(mem, x.difference.low[i], false);
        try high[i].append(mem, g, true);
        try low[i].append(mem, l, true);
        if (!high[i].divisible(20 * e) or !try low[i].small(a, 18 * e)) return error.Inaccurate;
        var v = try x.difference.correction[i].clone(mem);
        try v.append(mem, high[i], false);
        try v.append(mem, low[i], false);
        if (diagonal(i, rails)) try v.add(mem, .{ .m = 1, .exp = 0 }, true);
        if (v.signum() != 0) return error.IdentityMismatch;
    }
    return .{ .arena = arena, .high = high, .low = low, .denominator = x.denominator, .margin = x.price.margin };
}

test "local interval order and repeated auxiliary pin values with a signed high and low tail" {
    const t = std.testing;
    const a = t.allocator;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const mem = arena.allocator();
    const sel = [_]side.Label{.{ .word = .{ .length = 0, .value = 0 }, .exponent = -100 }};
    const theta = [_]side.Label{.{ .word = .{ .length = 0, .value = 0 }, .exponent = 0 }};
    const catalog = side.Catalog{ .selectors = &sel, .descriptors = &theta, .width = 0, .pins = &.{} };
    const m = plans.Model{ .rails = 2, .catalog = catalog, .source = &.{}, .settings = &.{}, .graph = .{ .bits = 5, .pins = &.{ 0, 1, 2, 3 }, .gates = &.{.equal(2, 3)} } };
    const original = try change.zeros(mem, 16);
    const target = try change.zeros(mem, 16);
    const c = try change.zeros(mem, 16);
    const g = try change.zeros(mem, 16);
    const l = try change.zeros(mem, 16);
    for (0..16) |i| {
        if ((i >> 2) % 3 == 0) try target[i].add(mem, .{ .m = 1, .exp = 0 }, false);
        try c[i].add(mem, .{ .m = 1, .exp = -2 }, false);
        try g[i].add(mem, .{ .m = -1, .exp = 2000 }, false);
        try l[i].add(mem, .{ .m = 1, .exp = -2000 }, false);
        for ([_]Sum{ target[i], c[i], g[i], l[i] }) |z| try original[i].append(mem, z, false);
    }
    const f = Family{ .original = original, .shortened = target, .settings = &.{target}, .difference = .{ .correction = c, .high = g, .low = l }, .denominator = 2 };
    const bs = [_]Branch{.{ .order = &.{ 1, 0 }, .slice = &.{ 0, 0 } }};
    var p = try project(a, m, f, &bs, .{});
    defer p.deinit();
    try p.verify(a, m, f, &bs, .{});
    try p.price.cheap();
    try t.expectEqual(2, p.price.tickets);
    try t.expectEqual(1901, p.difference.high[0].valuation().?);
    try t.expectEqual(-2099, p.difference.low[0].valuation().?);
    try t.expectError(error.InvalidAssignment, project(a, m, f, &bs, .{ .axes = 2 }));
    try t.expectError(error.InvalidInternalSum, project(a, m, f, &.{.{ .slice = &.{0} }}, .{}));
}

test "the two comparisons cancel on the self-applied source and the identity still costs two" {
    const t = std.testing;
    const a = t.allocator;
    const control = @import("controller.zig");
    const jobs = @import("feedback_jobs.zig");
    const pg = @import("program.zig");
    const source = try control.sourceBits(a, control.image(), 5, 256);
    defer a.free(source);
    const labels = [_]side.Label{ .{ .word = .{ .length = 1, .value = 0 }, .exponent = 0 }, .{ .word = .{ .length = 1, .value = 1 }, .exponent = 0 } };
    const theta = [_]side.Label{ .{ .word = .{ .length = 2, .value = 0 }, .exponent = 0 }, .{ .word = .{ .length = 2, .value = 1 }, .exponent = 1000 }, .{ .word = .{ .length = 2, .value = 2 }, .exponent = -1000 } };
    const catalog = side.Catalog{ .selectors = &labels, .descriptors = &theta, .width = 1, .pins = &.{ .{ .literal = 0 }, .{ .literal = 0 }, .{ .literal = 0 }, .{ .literal = 1 }, .{ .literal = 1 }, .{ .literal = 1 } } };
    const graph = pg.Program{ .bits = 3, .pins = &.{ 0, 1, 2 }, .gates = &.{ .equal(0, 1), .pin(2, 1) } };
    const m = plans.Model{ .rails = 1, .catalog = catalog, .source = source, .graph = graph, .settings = &.{.{ .key = .{ .old = 0 }, .exponent = 0, .task = graph }} };
    const layout = jobs.Layout{ .axes = 1, .p = 1, .intervals = 1, .channels = .{ .factors = 1, .quantum = 1, .lambda = 8, .per_factor = 16 } };
    var h = try jobs.Hardware.init(a, layout, .{});
    defer h.deinit();
    var y = try execution.self(a, h, m, .{});
    defer y.deinit();
    var memory = std.heap.ArenaAllocator.init(a);
    defer memory.deinit();
    const mem = memory.allocator();
    const raw = try change.zeros(mem, 8);
    const orig = try change.zeros(mem, 8);
    const target = try change.zeros(mem, 8);
    const c = try change.zeros(mem, 8);
    const g = try change.zeros(mem, 8);
    const l = try change.zeros(mem, 8);
    for ([_]usize{ 0, 3 }) |j| {
        for ([_]*Sum{ &orig[j], &orig[j + 4], &c[j], &raw[j + 4] }) |v| try v.add(mem, .{ .m = 1, .exp = 0 }, false);
        try g[j + 4].add(mem, .{ .m = -1, .exp = 1000 }, false);
        try l[j + 4].add(mem, .{ .m = -1, .exp = -1000 }, false);
        for (theta) |th| try target[j + 4].add(mem, .{ .m = 1, .exp = th.exponent }, false);
    }
    const f = Family{ .original = orig, .shortened = target, .settings = &.{ raw, raw, raw }, .denominator = 0, .difference = .{ .correction = c, .high = g, .low = l } };
    var x = try project(a, m, f, &.{ .{ .slice = &.{0} }, .{ .slice = &.{1} } }, .{});
    defer x.deinit();
    try t.expectEqual(1000, y.comparison.high[0].valuation().?);
    try t.expectEqual(-1000, y.comparison.low[0].valuation().?);
    var id = try recover(a, 1, x, y);
    defer id.deinit();
    try t.expectEqual(0, id.high[0].signum());
    try t.expectEqual(0, id.low[0].signum());
    try t.expectEqual(0, id.margin);
    try t.expectError(error.NoStrictSaving, x.price.cheap());
}
