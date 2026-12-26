//! Histogram and level reports for one six-point substep (§§10.2–10.7).
//! Each nonempty demand selects a unique catalog by its rounded direction.
//! The unweighted graph and per-base totals suffice for the public pass.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const energy = @import("energy.zig");
const slots = @import("slots.zig");
const shrink = @import("shrink.zig");
const hist = @import("histogram.zig");
const halving = @import("halving.zig");
const Q = @import("algebra.zig").Rational;
const t = std.testing;

pub const Entry = struct {
    /// Demand coordinates in units of 1 / denominator. Both nonnegative.
    direction: [2]usize,
    catalog: hist.Catalog,
};
fn order(x: [2]usize, y: [2]usize) math.Order {
    if (x[0] != y[0]) return math.order(x[0], y[0]);
    return math.order(x[1], y[1]);
}

/// The advice is public and sorted. One row can serve many occurrences.
pub const Menu = struct {
    denominator: usize,
    entries: []const Entry,
    pub fn validate(menu: Menu, m: usize) !void {
        if (m == 0 or menu.denominator == 0 or m % menu.denominator != 0) return error.InvalidDenominator;
        var last = [_]usize{ 0, 0 };
        for (menu.entries) |e| {
            if (order(e.direction, last) != .gt) return error.InvalidMenuOrder;
            last = e.direction;
            if (e.direction[0] > menu.denominator or e.direction[1] > menu.denominator) return error.InvalidDirection;
            try e.catalog.validate();
            if (e.catalog.m != m or e.catalog.kinds[0].widths.len != 8) return error.InvalidCatalog;
        }
    }
    pub fn find(menu: Menu, key: [2]usize) !usize {
        var l: usize = 0;
        var r = menu.entries.len;
        while (l < r) {
            const mid = l + (r - l) / 2;
            switch (order(key, menu.entries[mid].direction)) {
                .lt => r = mid,
                .gt => l = mid + 1,
                .eq => return mid,
            }
        }
        return error.MissingDirection;
    }
};

pub const Limits = struct {
    fields: usize,
    /// Each weighted cutoff applies over the disjoint union.
    high: u128,
    low: u128,
    /// Bound on m times the total number of templates.
    population: u128,
    /// Upper exclusive bound on each digit level.
    levels: usize,
    /// Bound on |j'| after both the histogram and digit shifts.
    exponent: u256,
};

pub const Header = struct {
    graph: slots.Graph,
    /// Number the blocks consecutively. A null map means a single block.
    block: ?[]const usize = null,
    menu: Menu,
    bounds: shrink.Bounds,
    scale: usize = 1,
    exponent: i256 = 0,
    limits: Limits,

    fn group(h: Header, v: usize) usize {
        return if (h.block) |map| map[v] else 0;
    }
    fn plan(h: Header, a: A) !Shape {
        const g = h.graph;
        if (@as(u128, g.arcs.len) * g.lanes > h.limits.fields) return error.FieldLimit;
        if (h.limits.levels == 0 or !math.isPowerOfTwo(h.scale)) return error.InvalidParameter;
        _ = try h.bounds.factor();
        try h.menu.validate(h.bounds.m);
        if (h.block) |map| if (map.len != g.bases) return error.InvalidBlocks;
        var layout = try slots.Plan.build(a, g);
        defer layout.deinit();
        const dims = layout.shape;
        var blocks: usize = 1;
        const seen = try a.alloc(bool, g.bases);
        defer a.free(seen);
        @memset(seen, false);
        for (0..g.bases) |v| {
            const id = h.group(v);
            if (id >= g.bases) return error.InvalidBlocks;
            seen[id] = true;
            blocks = @max(blocks, id + 1);
        }
        for (seen[0..blocks]) |has| if (!has) return error.InvalidBlocks;
        for (g.arcs) |e| if (h.group(e.from) != h.group(e.to)) return error.CrossBlock;
        return .{ .shape = dims, .blocks = blocks, .occurrences = g.arcs.len * g.lanes / 4 * 3, .positions = g.bases * (g.lanes / dims.K) };
    }
    fn match(h: Header, g: energy.Layout) !void {
        if (h.graph.bases != g.bases or h.graph.lanes != g.lanes or h.graph.arcs.len != g.arcs.len) return error.GraphMismatch;
        for (h.graph.arcs, g.arcs) |e, f| if (e.from != f.from or e.to != f.to or e.shift != f.shift) return error.GraphMismatch;
    }
};

const Shape = struct {
    shape: slots.Shape,
    blocks: usize,
    occurrences: usize,
    positions: usize,
};

/// Energy numbers have the common factor 31/80 removed. The first
/// placement retains slots 4..8. Counts of high and low are weighted.
pub const Totals = struct {
    occurrences: usize = 0,
    positions: usize = 0,
    templates: u128 = 0,
    high: u128 = 0,
    low: u128 = 0,
    combined_squares: u256 = 0,
    keep_first: u256 = 0,
    keep_second: u256 = 0,
    histogram: i256 = 0,
    digits: u128 = 0,
    selector_bits: u128 = 0,
    pinned: [2]u128 = .{ 0, 0 },
    widths: [8]u128 = @splat(0),

    pub fn add(dst: *Totals, part: Totals) !void {
        inline for (std.meta.fields(Totals)) |f| switch (@typeInfo(f.type)) {
            .int => @field(dst, f.name) = try math.add(f.type, @field(dst, f.name), @field(part, f.name)),
            .array => for (&@field(dst, f.name), @field(part, f.name)) |*x, y| {
                x.* = try math.add(u128, x.*, y);
            },
            else => unreachable,
        };
    }

    fn check(q: Totals, h: Header) !void {
        if (q.digits > @as(u128, q.positions) * (h.limits.levels - 1)) return error.LevelExceeded;
        if (q.high % h.bounds.m != 0 or q.low % h.bounds.m != 0) return error.InvalidCorrection;
        const f = try math.add(u128, q.high, q.low);
        if (f / h.bounds.m > q.templates or q.combined_squares > @as(u256, f) * f or
            @as(u512, q.combined_squares) * q.occurrences < @as(u256, f) * f) return error.InvalidCorrection;
        if (q.selector_bits < q.templates) return error.InvalidSelector;
        for (q.widths) |w| if (w < q.selector_bits) return error.InvalidSupply;
    }
};

pub const Decision = struct {
    totals: Totals,
    placement: slots.Choice,
    exponent: i256,
    population: u128,

    pub fn issue(h: Header, blocks: []const Totals) !Decision {
        if (h.bounds.m == 0 or h.limits.levels == 0 or blocks.len == 0) return error.InvalidParameter;
        var q = Totals{};
        for (blocks) |b| {
            try b.check(h);
            try q.add(b);
        }
        if (q.high > h.limits.high) return error.HighCutoff;
        if (q.low > h.limits.low) return error.LowCutoff;
        const population = try math.mul(u128, h.bounds.m, q.templates);
        if (population > h.limits.population) return error.Population;
        const exponent = try math.add(i256, try math.add(i256, h.exponent, q.histogram), q.digits);
        if (@abs(exponent) > h.limits.exponent) return error.Exponent;
        return .{ .totals = q, .placement = if (q.keep_first <= q.keep_second) .first else .second, .exponent = exponent, .population = population };
    }
};

pub const Settings = struct {
    /// One histogram per AB/CD pair. Empty demands have no selector.
    counts: []const []const usize,
    /// One common level per new position in base then lane order.
    levels: []const usize,
};

/// Public report tables are indexed independently of private lane widths.
pub const Reports = struct {
    bases: []const Totals,
    blocks: []const Totals,

    fn merge(a: A, h: Header, s: Shape, rows: []const Totals) ![]Totals {
        if (rows.len != h.graph.bases) return error.ReportShape;
        const blocks = try a.alloc(Totals, s.blocks);
        errdefer a.free(blocks);
        @memset(blocks, .{});
        for (rows, 0..) |row, v| {
            if (row.occurrences != s.occurrences / h.graph.bases or row.positions != s.positions / h.graph.bases) return error.ReportShape;
            try row.check(h);
            try blocks[h.group(v)].add(row);
        }
        return blocks;
    }

    /// τ must sum to the announced ξ. This pass is independent of
    /// all occurrence choices, selector words and private loads.
    pub fn issue(r: Reports, a: A, h: Header) !Decision {
        const s = try h.plan(a);
        if (r.blocks.len != s.blocks) return error.ReportShape;
        const fresh = try merge(a, h, s, r.bases);
        defer a.free(fresh);
        for (fresh, r.blocks) |x, y| if (!std.meta.eql(x, y)) return error.BlockMismatch;
        return Decision.issue(h, r.blocks);
    }

    /// A task can use this check to reject a public report that is
    /// internally consistent but incompatible with its assigned lanes.
    pub fn verify(r: Reports, a: A, h: Header, g: energy.Layout, settings: Settings) !Decision {
        const result = try r.issue(a, h);
        var actual = try Step.compile(a, h, g, settings);
        defer actual.deinit();
        for (r.bases, actual.bases) |claimed, fresh| if (!std.meta.eql(claimed, fresh)) return error.LocalMismatch;
        if (!std.meta.eql(actual.decision, result)) return error.DecisionMismatch;
        return result;
    }
};

pub const Record = struct {
    menu_index: ?usize,
    pins: [2]usize,
    selector: usize,
    templates: usize,
    exponent: i128,

    fn measure(a: A, h: Header, p: shrink.Input, i: usize, counts: []const usize, row: *shrink.Row) !Record {
        if (p.widths[i][0] == 0 and p.widths[i][1] == 0) {
            if (counts.len != 0) return error.NoncanonicalZero;
            row.* = .{ .supply = @splat(0) };
            return .{ .menu_index = null, .pins = .{ 0, 0 }, .selector = 0, .templates = 0, .exponent = 0 };
        }
        var d = try p.rounded(a, i, h.menu.denominator, h.bounds.m);
        defer d.deinit();
        const id = try h.menu.find(d.grid[0..2].*);
        var rec = try hist.Histogram.init(a, h.menu.entries[id].catalog, counts);
        defer rec.deinit();
        if (rec.length != d.copies) return error.WrongHistogram;
        row.* = try shrink.Row.fromHistogram(rec);
        return .{ .menu_index = id, .pins = d.padding[0..2].*, .selector = rec.selector, .templates = rec.length, .exponent = rec.exponent };
    }
    pub fn totals(r: Record, row: shrink.Row) !Totals {
        const f = try math.add(usize, row.high, row.low);
        var q = Totals{ .occurrences = 1, .templates = r.templates, .high = row.high, .low = row.low, .combined_squares = @as(u256, f) * f, .keep_first = shrink.sum4(row.supply[4..8]), .keep_second = shrink.sum4(row.supply[0..4]), .histogram = r.exponent, .selector_bits = r.selector, .pinned = .{ r.pins[0], r.pins[1] } };
        for (&q.widths, row.supply) |*v, x| v.* = x;
        return q;
    }
};

/// Owns the balanced splitting and compact fixed-degree wiring. Input
/// widths are borrowed. The menu and settings need only live through
/// compile unless a later check explicitly reuses them.
pub const Step = struct {
    allocator: A,
    input: shrink.Input,
    rows: []shrink.Row,
    records: []Record,
    charges: []halving.Occurrence,
    bases: []Totals,
    blocks: []Totals,
    decision: Decision,
    wiring: shrink.Wiring,

    pub fn deinit(s: *Step) void {
        s.wiring.deinit();
        s.allocator.free(s.blocks);
        s.allocator.free(s.bases);
        s.allocator.free(s.charges);
        s.allocator.free(s.records);
        s.allocator.free(s.rows);
        s.input.deinit();
        s.* = undefined;
    }

    pub fn reports(s: Step) Reports {
        return .{ .bases = s.bases, .blocks = s.blocks };
    }

    pub fn substep(s: Step) halving.Substep {
        return .{ .occurrences = s.charges };
    }

    pub fn compile(a: A, h: Header, g: energy.Layout, settings: Settings) !Step {
        try h.match(g);
        const s = try h.plan(a);
        if (settings.counts.len != s.occurrences or settings.levels.len != s.positions) return error.InvalidShape;
        var input = try shrink.Input.init(a, g, h.limits.fields);
        errdefer input.deinit();
        const rows = try a.alloc(shrink.Row, s.occurrences);
        errdefer a.free(rows);
        const records = try a.alloc(Record, s.occurrences);
        errdefer a.free(records);
        const charges = try a.alloc(halving.Occurrence, s.occurrences);
        errdefer a.free(charges);
        const bases = try a.alloc(Totals, g.bases);
        errdefer a.free(bases);
        @memset(bases, .{});
        for (settings.levels, 0..) |level, j| {
            if (level >= h.limits.levels) return error.LevelExceeded;
            const q = &bases[j / s.shape.residual / s.shape.tags];
            q.positions += 1;
            q.digits += level;
        }
        var scratch = std.heap.ArenaAllocator.init(a);
        defer scratch.deinit();
        for (records, rows, charges, settings.counts, 0..) |*r, *row, *charge, counts, i| {
            _ = scratch.reset(.retain_capacity);
            r.* = try Record.measure(scratch.allocator(), h, input, i, counts, row);
            charge.* = .{ .high = row.high, .low = row.low };
            const arc = i / s.shape.Q / s.shape.residual / s.shape.tags;
            try bases[h.graph.arcs[arc].from].add(try r.totals(row.*));
        }
        const blocks = try Reports.merge(a, h, s, bases);
        errdefer a.free(blocks);
        const decision = try Decision.issue(h, blocks);
        var wiring = try shrink.compileScaled(a, input, rows, h.bounds, h.scale);
        errdefer wiring.deinit();
        if (decision.placement != wiring.accounting.placement or
            decision.totals.combined_squares != wiring.accounting.correction_squares) return error.DecisionMismatch;
        return .{ .allocator = a, .input = input, .rows = rows, .records = records, .charges = charges, .bases = bases, .blocks = blocks, .decision = decision, .wiring = wiring };
    }
};

const test_menu = struct {
    const catalog = hist.Catalog{ .m = 2, .selector_bits = 2, .correction_bits = 1, .kinds = &.{
        .{ .class = .ordinary, .exponent = 3, .widths = &.{ 2, 0, 0, 0, 0, 0, 0, 0 } },
        .{ .class = .ordinary, .exponent = -2, .widths = &.{ 0, 0, 0, 0, 8, 0, 0, 0 } },
        .{ .class = .high, .exponent = 4096, .widths = &.{ 0, 0, 0, 0, 0, 0, 0, 0 } },
        .{ .class = .low, .exponent = -4096, .widths = &.{ 0, 0, 0, 0, 0, 0, 0, 0 } },
    } };
    const menu = Menu{ .denominator = 1, .entries = &.{
        .{ .direction = .{ 0, 1 }, .catalog = catalog },
        .{ .direction = .{ 1, 0 }, .catalog = catalog },
        .{ .direction = .{ 1, 1 }, .catalog = catalog },
    } };
};

test "the common choice uses the sum across two blocks and each correction cutoff" {
    const a = t.allocator;
    const n = try slots.Shape.minimum(2);
    const widths = try a.alloc(usize, n);
    defer a.free(widths);
    @memset(widths, 0);
    @memset(widths[0..6], 1);
    var arcs: [8]energy.Arc = undefined;
    var public: [8]slots.Arc = undefined;
    for (&arcs, &public, 0..) |*e, *v, i| {
        v.* = .{ .from = i / 2, .to = i / 2 ^ 1, .shift = 67 * i };
        e.* = .{ .from = v.from, .to = v.to, .shift = v.shift, .widths = widths };
    }
    const g = energy.Layout{ .bases = 4, .lanes = n, .arcs = &arcs };
    var h = Header{ .graph = .{ .bases = 4, .lanes = n, .arcs = &public }, .block = &.{ 0, 0, 1, 1 }, .menu = test_menu.menu, .bounds = .{ .m = 2, .j = try Q.init(63, 32), .c = Q.int(10000) }, .limits = .{ .fields = n * 8, .high = 2, .low = 2, .population = 96, .levels = 4, .exponent = 1024 }, .exponent = -11 };
    var bare = try shrink.Input.init(a, g, h.limits.fields);
    defer bare.deinit();
    const counts = try a.alloc([]const usize, bare.widths.len);
    defer a.free(counts);
    const levels = try a.alloc(usize, bare.packing.bases() * bare.packing.shape.residual);
    defer a.free(levels);
    @memset(levels, 0);
    levels[0] = 3;
    levels[levels.len - 1] = 2;
    var first: usize = 0;
    var second: usize = 0;
    var empty: ?usize = null;
    for (counts, bare.widths, 0..) |*c, w, i| {
        if (w[0] + w[1] == 0) {
            empty = i;
            c.* = &.{};
        } else if (i < counts.len / 2) {
            c.* = switch (first) {
                0 => &.{ 0, 0, 1, 0 },
                1 => &.{ 0, 0, 0, 1 },
                else => &.{ 1, 0, 0, 0 },
            };
            first += 1;
        } else {
            c.* = &.{ 0, 1, 0, 0 };
            second += 1;
        }
    }
    const settings = Settings{ .counts = counts, .levels = levels };
    var step = try Step.compile(a, h, g, settings);
    defer step.deinit();
    const r = step.reports();
    try t.expectEqualDeep(step.decision, try r.issue(a, h));
    try t.expectEqualDeep(step.decision, try r.verify(a, h, g, settings));
    try t.expectEqual(2, r.blocks.len);
    try t.expect(r.blocks[0].keep_first < r.blocks[0].keep_second);
    try t.expect(r.blocks[1].keep_first > r.blocks[1].keep_second);
    try t.expectEqual(slots.Choice.second, step.decision.placement);
    const q = step.decision.totals;
    try t.expectEqual(8, q.combined_squares);
    try t.expectEqual(2, q.high);
    try t.expectEqual(2, q.low);
    try t.expectEqual(2 * (first + second), step.decision.population);
    try t.expectEqual(@as(i256, -6) + 3 * @as(i256, first - 2) - 2 * @as(i256, second), step.decision.exponent);
    try t.expectEqual(5, q.digits);
    try t.expectEqual(first + second, q.templates);
    try t.expectEqual(2 * (first + second) + 2, q.selector_bits);
    try t.expectEqual(counts.len, step.substep().occurrences.len);
    try step.wiring.verify(a);
    h.limits.high = 1;
    try t.expectError(error.HighCutoff, r.issue(a, h));
    h.limits.high = 2;
    h.limits.low = 1;
    try t.expectError(error.LowCutoff, r.issue(a, h));
    h.limits.low = 2;
    h.limits.population = step.decision.population - 1;
    try t.expectError(error.Population, r.issue(a, h));
    h.limits.population = 96;
    h.limits.exponent = @abs(step.decision.exponent) - 1;
    try t.expectError(error.Exponent, r.issue(a, h));
    h.limits.exponent = 1024;
    step.bases[0].histogram += 1;
    try t.expectError(error.BlockMismatch, r.issue(a, h));
    step.blocks[0].histogram += 1;
    try t.expectError(error.LocalMismatch, r.verify(a, h, g, settings));
    levels[0] = 4;
    try t.expectError(error.LevelExceeded, Step.compile(a, h, g, settings));
    levels[0] = 3;
    counts[empty.?] = &.{ 0, 0, 0, 0 };
    try t.expectError(error.NoncanonicalZero, Step.compile(a, h, g, settings));
}

test "lookup by demand is canonical even when two term tables agree" {
    const menu = test_menu.menu;
    try menu.validate(2);
    try t.expectEqual(0, try menu.find(.{ 0, 1 }));
    try t.expectEqual(2, try menu.find(.{ 1, 1 }));
    try t.expectError(error.MissingDirection, menu.find(.{ 1, 2 }));
    const dup = Menu{ .denominator = 1, .entries = &.{ menu.entries[0], menu.entries[0] } };
    try t.expectError(error.InvalidMenuOrder, dup.validate(2));
    try t.expectError(error.InvalidDenominator, (Menu{ .denominator = 3, .entries = &.{} }).validate(2));
}
