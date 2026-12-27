//! Section 10.2. Pair the public width menu with checked six-site maps.
//! A routed term can be certified without constructing a dense tensor.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const routes = @import("wire_plan.zig");
const template = @import("template.zig");
const hist = @import("histogram.zig");
const reports = @import("shrink_reports.zig");
const energy = @import("energy.zig");
const six = energy.six;
const shrink = @import("shrink.zig");

pub const Limits = struct {
    /// Total storage charged in table cells, path bits and records.
    cells: usize = 1 << 20,
    /// Number of complete assignments visited when replaying dense terms.
    work: usize = 1 << 24,
};

/// For each role, first read the demand leg (if present), followed by
/// incident supply fields in edge order. All words are big-endian.
pub const Dense = [6][]const i8;

pub const Term = struct {
    class: hist.Class = .ordinary,
    exponent: i32 = 0,
    widths: [8]usize = @splat(0),
    maps: union(enum) {
        dense: Dense,
        /// One alternative comprising exactly widths in edge order.
        /// The input plan is borrowed for the duration of init.
        route: routes.Plan,
        /// AB through C. CD through M or N. All other bits are pinned.
        via_m,
        via_n,
    },
};

pub const Definition = struct {
    direction: [2]usize,
    terms: []const Term,
    selector_bits: usize = 2,
    correction_bits: usize = 0,
    /// Required when any fine type is a high or low correction.
    precision: ?template.Budget = null,
};

pub fn demandLeg(role: usize, bits: [2]usize) usize {
    return if (role < 4) bits[role / 2] else 0;
}

pub fn incident(e: energy.Edge, role: usize) bool {
    return e.u == role or e.v == role;
}

pub fn arity(role: usize, demand: [2]usize, widths: []const usize) !usize {
    if (role >= 6 or widths.len != 8) return error.InvalidShape;
    var n = demandLeg(role, demand);
    for (widths, six.supply) |v, e| if (incident(e, role)) {
        n = try math.add(usize, n, v);
    };
    return n;
}

pub fn power(k: usize) !usize {
    if (k >= @bitSizeOf(usize)) return error.CellLimit;
    return @as(usize, 1) << @intCast(k);
}

fn consume(left: *usize, n: usize) !void {
    if (left.* < n) return error.CellLimit;
    left.* -= n;
}

fn edges(a: A, shape: []const energy.Edge, widths: []const usize) ![]routes.Edge {
    var n: usize = 0;
    for (widths) |w| n = try math.add(usize, n, w);
    const out = try a.alloc(routes.Edge, n);
    var first: usize = 0;
    for (shape, widths) |e, w| {
        @memset(out[first..][0..w], .{ e.u, e.v });
        first += w;
    }
    return out;
}

pub const Link = struct {
    x: usize,
    /// Null means x must be zero. Otherwise require equal bits.
    y: ?usize = null,
};
pub const Links = [6][]const Link;
pub const Checked = union(enum) { dense: Dense, route: Links };
pub const Row = struct {
    demand: [2]usize,
    kinds: []const Checked,
    precision: ?template.Budget,
};

/// Construct the particular edge-disjoint two-hop paths used for a
/// fallback catalog. Their widths must still pass the energy check.
fn twoHops(a: A, demand: []routes.Edge, supply: []routes.Edge, term: Term) !routes.Plan {
    const ends = try a.alloc(usize, demand.len);
    const hops = try a.alloc(routes.Hop, try math.mul(usize, 2, demand.len));
    var offset: [8]usize = undefined;
    var n: usize = 0;
    for (&offset, term.widths) |*o, w| {
        o.* = n;
        n += w;
    }
    var used: [8]usize = @splat(0);
    for (demand, 0..) |d, i| {
        const pair: [2]usize = if (d[0] == 0) .{ 0, 4 } else if (term.maps == .via_m) .{ 2, 7 } else .{ 6, 3 };
        for (pair, 0..) |k, j| {
            if (used[k] >= term.widths[k]) return error.InsufficientWidth;
            hops[2 * i + j] = .{ .edge = offset[k] + used[k], .reverse = j == 1 };
            used[k] += 1;
        }
        ends[i] = 2 * (i + 1);
    }
    return .{ .allocator = a, .word = try a.dupe(usize, &.{0}), .source = supply, .ends = ends, .hops = hops, .visited = 0 };
}

fn route(a: A, out: A, width: [2]usize, term: Term) !Links {
    const demand = try edges(a, &six.demand, &width);
    const supply = try edges(a, &six.supply, &term.widths);
    const p = switch (term.maps) {
        .route => |r| r,
        .via_m, .via_n => try twoHops(a, demand, supply, term),
        .dense => unreachable,
    };
    if (p.word.len != 1) return error.InvalidWord;
    try p.verify(a, .{ .sites = 6, .demand = demand, .alternatives = &.{supply} });
    // Local bit order agrees with wire_plan.Dense. At each endpoint a
    // path consumes one bit. At an internal vertex it consumes a pair.
    var fields = [_]usize{ width[0], width[0], width[1], width[1], 0, 0 };
    const index = try a.alloc([2]usize, supply.len);
    for (supply, index) |edge, *pos| for (edge, 0..) |s, j| {
        pos[j] = fields[s];
        fields[s] += 1;
    };
    var lists: [6]std.ArrayList(Link) = @splat(.empty);
    var next: [6]usize = @splat(0);
    const used = try a.alloc(bool, supply.len);
    @memset(used, false);
    for (demand, 0..) |d, i| {
        var last = next[d[0]];
        next[d[0]] += 1;
        for (try p.path(i)) |hop| {
            used[hop.edge] = true;
            const port = @intFromBool(hop.reverse);
            const role = supply[hop.edge][port];
            try lists[role].append(a, .{ .x = last, .y = index[hop.edge][port] });
            last = index[hop.edge][1 - port];
        }
        try lists[d[1]].append(a, .{ .x = last, .y = next[d[1]] });
        next[d[1]] += 1;
    }
    for (supply, used, index) |edge, active, pos| {
        if (active) continue;
        for (edge, pos) |s, j| try lists[s].append(a, .{ .x = j });
    }
    var result: Links = undefined;
    for (&result, lists) |*links, list| links.* = try out.dupe(Link, list.items);
    return result;
}

fn mask(n: usize) usize {
    return (@as(usize, 1) << @intCast(n)) - 1;
}

/// Reconstruct the four external values without ever forming a Kronecker
/// product of the supply tensor and all six matrices.
fn unpack(d: [2]usize, i: usize) [6]usize {
    var x = i;
    var coords: [6]usize = @splat(0);
    for (0..4) |j| {
        const k = 3 - j;
        const width = d[k / 2];
        coords[k] = x & mask(width);
        x >>= @intCast(width);
    }
    return coords;
}

fn image(source: Dense, widths: [8]usize, wires: usize, coords: [6]usize) i128 {
    var sum: i128 = 0;
    for (0..wires) |assignment| {
        var ids = coords;
        var x = assignment;
        for (six.supply, widths) |edge, n| {
            for ([_]usize{ edge.u, edge.v }) |role| ids[role] = (ids[role] << @intCast(n)) | (x & mask(n));
            x >>= @intCast(n);
        }
        var v: i8 = 1;
        for (source, ids) |row, idx| v *= row[idx];
        sum += v;
    }
    return sum;
}

fn checkDigit(term: Term, window: ?template.Budget.Range) !void {
    if (window) |r| {
        const v = term.exponent;
        switch (term.class) {
            .ordinary => if (v < r.bottom or v >= r.high) return error.OrdinaryExponent,
            .high => if (v < r.high or v > r.top) return error.CorrectionExponent,
            .low => if (v < r.bottom or v > -r.low) return error.CorrectionExponent,
        }
    } else if (term.class != .ordinary) return error.MissingPrecision;
}

fn validate(a: A, scratch: A, mem: A, def: Definition, d: [2]usize, left: *Limits) !Row {
    const window = if (def.precision) |p| try p.range() else null;
    if (def.precision) |budget| {
        var numbers: [3]usize = @splat(0);
        for (def.terms) |term| numbers[@intFromEnum(term.class)] += 1;
        if (budget.selector_bits < @bitSizeOf(usize) and numbers[0] > try power(budget.selector_bits)) return error.CopyBudgetExceeded;
        const err = window.?.error_bits;
        if (err < @bitSizeOf(usize) and @max(numbers[1], numbers[2]) > try power(err)) return error.CorrectionBudget;
    }
    const kinds = try mem.alloc(Checked, def.terms.len);
    const counts = try scratch.alloc(usize, def.terms.len);
    var all_routes = true;
    var visits: usize = 0;
    for (def.terms, kinds, counts) |term, *kind, *n| {
        try checkDigit(term, window);
        switch (term.maps) {
            .dense => |rows| {
                var store: Dense = undefined;
                var total: usize = 0;
                for (term.widths) |w| total = try math.add(usize, total, w);
                n.* = try power(total);
                all_routes = false;
                for (rows, &store, 0..) |row, *cells, role| {
                    if (row.len != try power(try arity(role, d, &term.widths))) return error.InvalidShape;
                    try consume(&left.cells, row.len);
                    var nonzero: usize = 0;
                    for (row) |v| {
                        if (v < -1 or v > 1) return error.InvalidDigit;
                        nonzero += @intFromBool(v != 0);
                    }
                    if (term.class != .ordinary and nonzero != 1) return error.NonCoordinateCorrection;
                    cells.* = try mem.dupe(i8, row);
                }
                kind.* = .{ .dense = store };
            },
            else => {
                if (term.class != .ordinary) return error.NonCoordinateCorrection;
                try consume(&left.cells, d[0]);
                try consume(&left.cells, d[1]);
                for (term.widths) |w| try consume(&left.cells, w);
                kind.* = .{ .route = try route(scratch, mem, d, term) };
                n.* = 1;
            },
        }
        visits = try math.add(usize, visits, n.*);
    }
    // For a routed term the image is the demand by path disjointness.
    // Checking the common scalar suffices if there are no dense terms.
    const size = if (all_routes) 1 else try power(try math.mul(usize, 2, try math.add(usize, d[0], d[1])));
    if (visits > left.work / size) return error.OperationBudgetExceeded;
    left.work -= visits * size;
    for (0..size) |i| {
        const coords: [6]usize = if (all_routes) @splat(0) else unpack(d, i);
        const target: i64 = @intFromBool(coords[0] == coords[1] and coords[2] == coords[3]);
        var value = template.search.Entry{};
        defer value.deinit(a);
        for (def.terms, counts) |term, n| {
            const v: i128 = switch (term.maps) {
                .dense => |rows| image(rows, term.widths, n, coords),
                else => target,
            };
            const dst = switch (term.class) {
                .ordinary => &value.z,
                .high => &value.high,
                .low => &value.low,
            };
            try dst.add(a, .{ .m = v, .exp = term.exponent }, false);
        }
        if (def.precision) |p| {
            try value.verify(a, target, p);
        } else {
            try value.z.add(a, .{ .m = target, .exp = 0 }, true);
            if (value.z.signum() != 0) return error.IncorrectIdentity;
        }
    }
    return .{ .demand = d, .kinds = kinds, .precision = def.precision };
}

pub const Book = struct {
    arena: std.heap.ArenaAllocator,
    menu: reports.Menu,
    rows: []const Row,
    m: usize,
    used: Limits,

    pub fn deinit(b: *Book) void {
        b.arena.deinit();
        b.* = undefined;
    }

    /// Copy the width catalog, verify every term, and own all local data.
    pub fn init(a: A, m: usize, denominator: usize, defs: []const Definition, limits: Limits) !Book {
        if (m == 0 or denominator == 0 or m % denominator != 0) return error.InvalidDenominator;
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        const mem = arena.allocator();
        var left = limits;
        try consume(&left.cells, defs.len);
        const entries = try mem.alloc(reports.Entry, defs.len);
        const rows = try mem.alloc(Row, defs.len);
        for (defs, entries) |def, *entry| {
            try consume(&left.cells, def.terms.len);
            const kinds = try mem.alloc(hist.Kind, def.terms.len);
            for (def.terms, kinds) |term, *k| k.* = .{ .class = term.class, .exponent = term.exponent, .widths = try mem.dupe(usize, &term.widths) };
            entry.* = .{ .direction = def.direction, .catalog = .{ .m = m, .kinds = kinds, .selector_bits = def.selector_bits, .correction_bits = def.correction_bits } };
        }
        const menu = reports.Menu{ .denominator = denominator, .entries = entries };
        try menu.validate(m);
        var scratch = std.heap.ArenaAllocator.init(a);
        defer scratch.deinit();
        for (defs, rows) |def, *row| {
            _ = scratch.reset(.retain_capacity);
            if (def.precision) |budget| if (budget.width != m / denominator) return error.WrongPower;
            const d = [2]usize{ def.direction[0] * (m / denominator), def.direction[1] * (m / denominator) };
            row.* = try validate(a, scratch.allocator(), mem, def, d, &left);
        }
        return .{ .arena = arena, .menu = menu, .rows = rows, .m = m, .used = .{ .cells = limits.cells - left.cells, .work = limits.work - left.work } };
    }
};

pub const Via = enum { m, n };

pub fn routed(d: [2]usize, via: Via) Term {
    var term = Term{ .maps = if (via == .m) .via_m else .via_n };
    term.widths[0] = d[0];
    term.widths[4] = d[0];
    term.widths[if (via == .m) 2 else 6] = d[1];
    term.widths[if (via == .m) 7 else 3] = d[1];
    return term;
}

fn before(_: void, x: [2]usize, y: [2]usize) bool {
    return if (x[0] != y[0]) x[0] < y[0] else x[1] < y[1];
}

/// Cover just the directions that occur in an actual packed input. This
/// supplies exact values, independently of whether the price contracts.
pub fn automatic(a: A, p: shrink.Input, m: usize, den: usize, via: Via, limits: Limits) !Book {
    if (m == 0 or den == 0 or m % den != 0) return error.InvalidDenominator;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const mem = arena.allocator();
    var set: std.AutoArrayHashMapUnmanaged([2]usize, void) = .empty;
    for (p.widths, 0..) |v, i| {
        if (v[0] == 0 and v[1] == 0) continue;
        var r = try p.rounded(a, i, den, m);
        defer r.deinit();
        try set.put(mem, r.grid[0..2].*, {});
        if (set.count() > limits.cells) return error.CellLimit;
    }
    const dirs = try mem.dupe([2]usize, set.keys());
    std.mem.sort([2]usize, dirs, {}, before);
    const defs = try mem.alloc(Definition, dirs.len);
    const terms = try mem.alloc(Term, dirs.len);
    for (dirs, defs, terms, 0..) |direction, *def, *term, i| {
        term.* = routed(.{ direction[0] * (m / den), direction[1] * (m / den) }, via);
        def.* = .{ .direction = direction, .terms = terms[i..][0..1] };
    }
    return Book.init(a, m, den, defs, limits);
}

const one: []const i8 = &.{1};
const eq: []const i8 = &.{ 1, 0, 0, 1 };
const ordinary = Term{ .widths = .{ 1, 0, 0, 0, 1, 0, 0, 0 }, .maps = .{ .dense = .{ eq, eq, eq, one, one, one } } };

fn small(a: A) !void {
    var term = ordinary;
    var first = [_]i8{ 1, 0, 0, 1 };
    term.maps.dense[0] = &first;
    var alt = routed(.{ 1, 0 }, .m);
    term.exponent = -1;
    alt.exponent = -1;
    alt.widths[7] = 1;
    var book = try Book.init(a, 1, 1, &.{.{ .direction = .{ 1, 0 }, .terms = &.{ term, alt } }}, .{});
    defer book.deinit();
    first[0] = -1;
    try t.expectEqual(1, book.rows[0].kinds[0].dense[0][0]);
    try t.expectEqual(Link{ .x = 0, .y = 1 }, book.rows[0].kinds[1].route[2][0]);
    try t.expectEqual(Link{ .x = 0 }, book.rows[0].kinds[1].route[4][0]);
    try t.expectEqual(20, book.used.work);
}

test "weighted mixed dense and routed identity owns the maps and forces unused bits" {
    try t.checkAllAllocationFailures(t.allocator, small, .{});
}

test "two powers of two can cancel at very distant signed exponents" {
    const a = t.allocator;
    var positive = ordinary;
    positive.exponent = -1000000000;
    var negative = positive;
    negative.maps.dense[5] = &.{-1};
    const terms = [_]Term{ ordinary, positive, negative };
    const x = Definition{ .direction = .{ 1, 0 }, .terms = &terms, .selector_bits = 3 };
    var b = try Book.init(a, 1, 1, &.{x}, .{});
    defer b.deinit();
    negative.maps.dense[5] = one;
    try t.expectError(error.IncorrectIdentity, Book.init(a, 1, 1, &.{.{ .direction = .{ 1, 0 }, .terms = &.{ ordinary, positive, negative }, .selector_bits = 3 }}, .{}));
    try t.expectError(error.OperationBudgetExceeded, Book.init(a, 1, 1, &.{x}, .{ .work = 47 }));
    try t.expectError(error.CellLimit, Book.init(a, 1, 1, &.{x}, .{ .cells = 8 }));
}

test "high and low coordinate corrections must meet the promised window" {
    const a = t.allocator;
    const z: []const i8 = &.{ 1, 0 };
    var hi = Term{ .class = .high, .exponent = 2, .maps = .{ .dense = .{ z, z, one, one, one, one } } };
    var lo = hi;
    lo.class = .low;
    lo.exponent = -4;
    hi.maps.dense[3] = &.{-1};
    var lo_cancel = lo;
    lo_cancel.maps.dense[3] = &.{-1};
    var hi_cancel = hi;
    hi_cancel.maps.dense[3] = one;
    var terms = [_]Term{ ordinary, hi, hi_cancel, lo, lo_cancel };
    var x = Definition{ .direction = .{ 1, 0 }, .terms = &terms, .correction_bits = 1 };
    try t.expectError(error.MissingPrecision, Book.init(a, 1, 1, &.{x}, .{}));
    x.precision = .{ .width = 1, .high = 2, .low = 2, .extra = 2, .selector_bits = 1 };
    var book = try Book.init(a, 1, 1, &.{x}, .{});
    defer book.deinit();
    terms[3].exponent = -1;
    try t.expectError(error.CorrectionExponent, Book.init(a, 1, 1, &.{x}, .{}));
    terms[3].exponent = -4;
    terms[2].maps.dense[0] = &.{ -1, 1 };
    try t.expectError(error.NonCoordinateCorrection, Book.init(a, 1, 1, &.{x}, .{}));
}

test "route certificate alone checks both demands on two thousand bits" {
    const a = t.allocator;
    const m = 1000;
    var terms = [_]Term{ routed(.{ m, m }, .m), routed(.{ m, m }, .n) };
    terms[0].exponent = -1;
    terms[1].exponent = -1;
    const def = Definition{ .direction = .{ 1, 1 }, .terms = &terms };
    var b = try Book.init(a, m, 1, &.{def}, .{ .work = 2 });
    defer b.deinit();
    try t.expectEqual(m * 2, b.rows[0].kinds[0].route[2].len);
    terms[0].widths[7] -= 1;
    try t.expectError(error.InsufficientWidth, Book.init(a, m, 1, &.{def}, .{}));
}

test "discover the required directions in a regular packed graph" {
    const a = t.allocator;
    const n = try @import("slots.zig").Shape.minimum(2);
    const w = try a.alloc(usize, n);
    defer a.free(w);
    @memset(w, 0);
    w[0] = 2;
    var arcs: [4]energy.Arc = undefined;
    for (&arcs, 0..) |*e, i| e.* = .{ .from = i / 2, .to = (i / 2) ^ 1, .shift = i, .widths = w };
    var input = try shrink.Input.init(a, .{ .bases = 2, .lanes = n, .arcs = &arcs }, n * 4);
    defer input.deinit();
    var b = try automatic(a, input, 2, 1, .n, .{});
    defer b.deinit();
    try t.expectEqual([2]usize{ 0, 2 }, b.rows[try b.menu.find(.{ 0, 1 })].demand);
}
