//! Exterior regrouping, unsigned path counts and exponent trimming in
//! §15. The old setting is a pair (selector, descriptor). A public
//! compressed setting has the independent key (j₀, ξ, τ₁).
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const pg = @import("program.zig");
const side = @import("feedback_side.zig");
const wide = @import("wide.zig");
const Sum = wide.Sum;
const change = @import("stage_descent_change.zig");
const sort = @import("routing.zig").sort;

pub const Key = struct {
    old: i64,
    xi: u128 = 0,
    tau: u128 = 0,
    fn before(x: Key, y: Key) bool {
        if (x.old != y.old) return x.old < y.old;
        if (x.xi != y.xi) return x.xi < y.xi;
        return x.tau < y.tau;
    }
};
pub const Class = enum { low, keep, high };

pub const Setting = struct {
    key: Key,
    exponent: i64,
    /// The rail endpoints occur first, followed by the side pins.
    task: pg.Program,

    pub fn classify(s: Setting, rails: usize) Class {
        if (s.exponent < -30 * @as(i128, rails)) return .low;
        if (s.exponent >= 20 * @as(i128, rails)) return .high;
        return .keep;
    }
};

pub const Model = struct {
    rails: usize,
    catalog: side.Catalog,
    source: []const u1,
    graph: pg.Program,
    settings: []const Setting,

    pub fn coordinates(m: Model) !usize {
        if (m.rails == 0 or m.rails >= @bitSizeOf(usize) / 2) return error.InvalidFrame;
        return @as(usize, 1) << @intCast(2 * m.rails);
    }

    pub fn selectorBits(m: Model) u8 {
        return @as(u8, math.log2_int_ceil(usize, @max(1, m.settings.len))) + 1;
    }

    /// Leading zero and a zero payload designate identity. The other
    /// branch contains the setting's position in the public catalog.
    pub fn encode(m: Model, id: ?usize) !side.Word {
        const width = m.selectorBits();
        const i = id orelse return .{ .length = width, .value = 0 };
        if (i >= m.settings.len or m.settings[i].classify(m.rails) != .keep) return error.InvalidSelector;
        return .{ .length = width, .value = (@as(u128, 1) << @intCast(width - 1)) | i };
    }

    pub fn decode(m: Model, code: side.Word) !?usize {
        try code.check();
        if (code.length != m.selectorBits()) return error.InvalidSelector;
        if (code.value == 0) return null;
        const tag = @as(u128, 1) << @intCast(code.length - 1);
        if (code.value < tag) return error.InvalidSelector;
        const i: usize = @intCast(code.value - tag);
        if (i >= m.settings.len or m.settings[i].classify(m.rails) != .keep) return error.InvalidSelector;
        return i;
    }

    pub fn check(m: Model, a: A, b: Limits) !void {
        const n = try m.coordinates();
        if (m.selectorBits() > b.selector_bits) return error.SelectorLimit;
        try m.catalog.check(a, m.source.len);
        const c = m.catalog;
        if (c.width >= @bitSizeOf(usize) - 2 * m.rails) return error.Overflow;
        if (m.graph.pins.len != 2 * m.rails + c.width) return error.InvalidShape;
        if (n > b.operations) return error.OperationBudgetExceeded;
        const v = if (b.height >= 21) @as(u128, 1) << 63 else @as(u128, 1) << @intCast(3 * b.height);
        const limit = if (b.height >= 16) @as(u128, 1) << 64 else @as(u128, 1) << @intCast(4 * b.height);
        if (100 * m.rails + v > limit) return error.InsufficientScale;
        for (c.selectors) |d| {
            if (d.word.length > b.selector_bits) return error.SelectorLimit;
            if (@abs(d.exponent) > 100 * m.rails) return error.InvalidExponent;
        }
        for (c.descriptors) |t| {
            if (t.word.length > b.descriptor_bits) return error.DescriptorLimit;
            if (@abs(t.exponent) > v) return error.InvalidExponent;
        }
        const keys = try a.alloc(Key, m.settings.len);
        defer a.free(keys);
        for (m.settings, keys) |s, *k| {
            if (s.task.pins.len != m.graph.pins.len) return error.InvalidShape;
            if (@abs(s.key.old) > limit) return error.InvalidExponent;
            k.* = s.key;
        }
        try sort(Key, a, keys, Key.before);
        if (keys.len != 0) for (keys[1..], keys[0 .. keys.len - 1]) |x, y|
            if (std.meta.eql(x, y)) return error.DuplicateSetting;
    }
};

pub const Limits = struct {
    /// V = 2^height. Saturating above the signed exponent width
    /// preserves comparisons without ever constructing V³ or V⁴.
    height: u32 = 64,
    selector_bits: usize = 128,
    descriptor_bits: usize = 128,
    operations: u128 = 10_000_000,
    /// A tighter path bound may be imposed by the second compressor.
    path_bits: ?u32 = null,
};

pub const Pair = struct {
    old: side.Pair,
    exponent: i64,
    pin: usize,

    fn before(x: Pair, y: Pair) bool {
        if (x.exponent != y.exponent) return x.exponent < y.exponent;
        if (x.old.selector != y.old.selector) return x.old.selector < y.old.selector;
        return x.old.descriptor < y.old.descriptor;
    }
};

pub const Bucket = struct { first: usize, len: usize };

pub const Index = struct {
    pins: usize,
    pairs: []Pair,

    /// The array is owned by the supplied allocator, normally an arena.
    pub fn build(a: A, m: Model) !Index {
        const c = m.catalog;
        if (c.width >= @bitSizeOf(usize)) return error.Overflow;
        const pairs = try a.alloc(Pair, try math.mul(usize, c.selectors.len, c.descriptors.len));
        errdefer a.free(pairs);
        var k: usize = 0;
        for (0..c.selectors.len) |d| for (0..c.descriptors.len) |t| {
            const p = side.Pair{ .selector = d, .descriptor = t };
            var pin: usize = 0;
            for (try c.row(p)) |v| pin = 2 * pin + try v.value(m.source);
            pairs[k] = .{ .old = p, .exponent = try c.exponent(p), .pin = pin };
            k += 1;
        };
        try sort(Pair, a, pairs, Pair.before);
        return .{ .pins = @as(usize, 1) << @intCast(c.width), .pairs = pairs };
    }

    fn lower(i: Index, e: i64, strict: bool) usize {
        var lo: usize = 0;
        var hi = i.pairs.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            const j = i.pairs[mid].exponent;
            if (j < e or (strict and j == e)) lo = mid + 1 else hi = mid;
        }
        return lo;
    }

    pub fn bucket(i: Index, j: i64) Bucket {
        const start = i.lower(j, false);
        return .{ .first = start, .len = i.lower(j, true) - start };
    }

    pub fn at(i: Index, j: i64) []const Pair {
        const b = i.bucket(j);
        return i.pairs[b.first..][0..b.len];
    }
};

pub const Statistics = struct {
    kept: usize = 0,
    high: usize = 0,
    low: usize = 0,
    /// Counts all pairs in each kept bucket, including repeated pins.
    receipts: usize = 0,
    operations: u128 = 0,
};

/// F − Ẑ = high + low. The pretrim and discarded tails each have
/// their own independently verified precision bounds.
pub const Result = struct {
    arena: std.heap.ArenaAllocator,
    index: Index,
    stats: Statistics,
    zhat: []Sum,
    total: []Sum,
    reduced: []Sum,
    unsigned: []Sum,
    high: []Sum,
    low: []Sum,

    pub fn deinit(r: *Result) void {
        r.arena.deinit();
        r.* = undefined;
    }

    pub fn verify(r: Result, a: A, m: Model, b: Limits) !void {
        var t = try evaluate(a, m, b);
        defer t.deinit();
        if (!std.meta.eql(r.stats, t.stats) or r.index.pins != t.index.pins or r.index.pairs.len != t.index.pairs.len)
            return error.InvalidReport;
        for (r.index.pairs, t.index.pairs) |x, y| if (!std.meta.eql(x, y)) return error.InvalidPair;
        inline for (.{ "zhat", "total", "reduced", "unsigned", "high", "low" }) |key|
            if (!try change.equal(a, @field(r, key), @field(t, key))) return error.InvalidReport;
    }
};

fn debit(remaining: *u128, visits: u128) !void {
    if (remaining.* < visits) return error.OperationBudgetExceeded;
    remaining.* -= visits;
}

pub fn evaluate(a: A, m: Model, b: Limits) !Result {
    try m.check(a, b);
    const n = try m.coordinates();
    const e: i64 = @intCast(m.rails);
    const bits = @min(9 * e, @as(i64, b.path_bits orelse math.maxInt(u32)));
    var remaining = b.operations;
    try debit(&remaining, @as(u128, m.catalog.selectors.len) * m.catalog.descriptors.len * n);
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    const mem = arena.allocator();
    const index = try Index.build(mem, m);
    const zhat = try change.zeros(mem, n);
    const full = try change.zeros(mem, n);
    const reduced = try change.zeros(mem, n);
    const unsigned = try change.zeros(mem, n);
    const high = try change.zeros(mem, n);
    const low = try change.zeros(mem, n);
    var stats = Statistics{};
    {
        var graph = try m.graph.contractWideBudget(a, false, &remaining);
        defer graph.deinit();
        for (index.pairs) |p| for (zhat, 0..) |*x, j|
            try x.appendShifted(mem, graph.data[j * index.pins + p.pin], p.exponent, false);
    }
    for (m.settings) |v| {
        const pairs = index.at(v.key.old);
        const class = v.classify(m.rails);
        switch (class) {
            .low => stats.low += 1,
            .high => stats.high += 1,
            .keep => {
                stats.kept += 1;
                stats.receipts = try math.add(usize, stats.receipts, pairs.len);
            },
        }
        try debit(&remaining, @as(u128, n) * pairs.len);
        var term = try v.task.contractWideBudget(a, false, &remaining);
        defer term.deinit();
        var absolute = try v.task.contractWideBudget(a, true, &remaining);
        defer absolute.deinit();
        for (pairs) |p| for (0..n) |j| {
            const k = j * index.pins + p.pin;
            const x = term.data[k];
            const y = absolute.data[k];
            if (!x.divisible(0) or !y.divisible(0) or y.signum() < 0) return error.NonIntegral;
            try unsigned[j].append(mem, y, false);
            try full[j].appendShifted(mem, x, v.exponent, false);
            const cls = switch (class) {
                .low => &low[j],
                .high => &high[j],
                .keep => &reduced[j],
            };
            try cls.appendShifted(mem, x, v.exponent, false);
        };
    }
    for (0..n) |i| {
        if (!try unsigned[i].atMostPower(a, bits)) return error.PathCountExceeded;
        if (!high[i].divisible(20 * e) or !try low[i].small(a, 21 * e)) return error.TruncationError;
        // Ẑ − total = G + L before trimming. Negate both this
        // difference and the discarded tails to obtain F − Ẑ.
        var g = try zhat[i].clone(mem);
        try g.append(mem, full[i], true);
        const tiny = change.separate(mem, &g, 20 * e) catch |err| switch (err) {
            error.Inaccurate => return error.CompressionMismatch,
            else => return err,
        };
        const h = try g.shifted(mem, 0, true);
        const l = try tiny.shifted(mem, 0, true);
        var out_h = h;
        var out_l = l;
        try out_h.append(mem, high[i], true);
        try out_l.append(mem, low[i], true);
        if (!out_h.divisible(20 * e) or !try out_l.small(a, 19 * e)) return error.Inaccurate;
        var delta = try reduced[i].clone(mem);
        try delta.append(mem, zhat[i], true);
        try delta.append(mem, out_h, true);
        try delta.append(mem, out_l, true);
        if (delta.signum() != 0) return error.Inaccurate;
        high[i] = out_h;
        low[i] = out_l;
    }
    stats.operations = b.operations - remaining;
    return .{ .arena = arena, .index = index, .stats = stats, .zhat = zhat, .total = full, .reduced = reduced, .unsigned = unsigned, .high = high, .low = low };
}

test "equal pins count twice, public settings stay distinct and the exact trim endpoints are asymmetric" {
    const t = std.testing;
    const a = t.allocator;
    const selectors = [_]side.Label{ .{ .word = .{ .length = 0, .value = 0 }, .exponent = -5 }, .{ .word = .{ .length = 1, .value = 0 }, .exponent = -5 } };
    const theta = [_]side.Label{.{ .word = .{ .length = 1, .value = 0 }, .exponent = 4 }};
    const cat = side.Catalog{ .selectors = &selectors, .descriptors = &theta, .width = 1, .pins = &.{ .{ .literal = 1 }, .{ .literal = 1 } } };
    const term = pg.Program{ .bits = 3, .pins = &.{ 0, 1, 2 }, .gates = &.{ .equal(0, 1), .sign(2) } };
    const settings = [_]Setting{
        .{ .key = .{ .old = -1 }, .task = term, .exponent = -1 },
        .{ .key = .{ .old = -1, .xi = 1 }, .task = term, .exponent = -31 },
        .{ .key = .{ .old = -1, .tau = 1 }, .task = term, .exponent = 20 },
        .{ .key = .{ .old = 5 }, .task = term, .exponent = -30 },
    };
    var model = Model{ .rails = 1, .catalog = cat, .source = &.{}, .graph = term, .settings = &settings };
    var r = try evaluate(a, model, .{});
    defer r.deinit();
    try r.verify(a, model, .{});
    try t.expectEqual(2, r.index.at(-1).len);
    try t.expectEqual(2, r.stats.kept);
    try t.expectEqual(2, r.stats.receipts);
    try t.expectEqual(-1, r.reduced[0].signum());
    try t.expectEqual(0, r.reduced[0].valuation().?);
    try t.expectEqual(0, r.high[0].signum());
    try t.expectEqual(0, r.low[0].signum());
    try t.expectEqual(3, (try model.decode(try model.encode(3))).?);
    try t.expectError(error.InvalidSelector, model.encode(1));
    try t.expectError(error.PathCountExceeded, evaluate(a, model, .{ .path_bits = 2 }));
    var bad = settings;
    bad[0].exponent = 1;
    model.settings = &bad;
    try t.expectError(error.CompressionMismatch, evaluate(a, model, .{}));
    bad[0].key = bad[1].key;
    try t.expectError(error.DuplicateSetting, evaluate(a, model, .{}));
}
