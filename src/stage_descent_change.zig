//! Signed path substitution at a single height of Lemma 14.1.
//! Each descriptor owns a row-major table of old signed paths and
//! one equally shaped replacement table per §13 setting.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const wide = @import("wide.zig");
const Sum = wide.Sum;
const cost = @import("stage_descent_cost.zig");

pub const Parameters = struct {
    rails: usize,
    /// C₁ and c of §14. c must exceed C₁ + 5000.
    path_rate: u32,
    precision: u32,
    /// A bound |increment| ≤ shift_rate U.
    shift_rate: u32,
    descriptor_bits: usize,

    pub fn window(p: Parameters, W: u128, U: u128) !Window {
        if (p.rails == 0 or p.rails > W or U < W or U - W > W) return error.InvalidVolume;
        if (p.precision <= @as(u64, p.path_rate) + 5000) return error.InvalidPrecision;
        const top = @as(u256, 2048) * p.rails;
        const bottom = top + (@as(u256, p.path_rate) + 2) * W;
        const shift = @as(u256, p.shift_rate) * U;
        return .{
            .lower = -(math.cast(i64, bottom) orelse return error.Overflow),
            .upper = math.cast(i64, top) orelse return error.Overflow,
            .path_bits = math.cast(i64, @as(u256, p.path_rate) * W) orelse return error.Overflow,
            .routing_bits = math.cast(i64, @as(u256, p.precision) * U) orelse return error.Overflow,
            .max_increment = math.cast(i64, shift) orelse return error.Overflow,
            .denominator = math.cast(i64, bottom + shift) orelse return error.Overflow,
        };
    }
};

pub const Window = struct {
    lower: i64,
    upper: i64,
    path_bits: i64,
    routing_bits: i64,
    max_increment: i64,
    denominator: i64,

    pub fn present(w: Window, j: i64) bool {
        return w.lower <= j and j < w.upper;
    }
};

pub const Table = union(enum) {
    small: []const i128,
    wide: []const Sum,

    fn validate(t: Table, n: usize) !void {
        switch (t) {
            .small => |v| if (v.len != n) return error.InvalidShape,
            .wide => |v| {
                if (v.len != n) return error.InvalidShape;
                for (v) |x| {
                    try x.validate();
                    if (!x.divisible(0)) return error.NonIntegral;
                }
            },
        }
    }
    pub fn append(t: Table, a: A, out: *Sum, i: usize, offset: i64, negate: bool) !void {
        switch (t) {
            .small => |v| {
                if (i >= v.len) return error.InvalidIndex;
                try out.add(a, .{ .m = v[i], .exp = offset }, negate);
            },
            .wide => |v| {
                if (i >= v.len) return error.InvalidIndex;
                try out.appendShifted(a, v[i], offset, negate);
            },
        }
    }
};

pub const Setting = struct {
    increment: i64,
    discard: bool,
    output: Table,
};

pub const Descriptor = struct {
    exponent: i64,
    /// Values in {-1,0,1}. The last index is the exterior coordinate.
    old: []const i8,
    /// Descriptors outside the interval may omit this table altogether.
    settings: []const Setting = &.{},
};

/// The integral grouped output, before applying the scalar shift.
/// No two labels are fused, even when all their entries agree.
pub const Piece = struct {
    descriptor: usize,
    setting: usize,
    discard: bool,
    exponent: i64,
    group: []Sum,
};

pub const Statistics = struct {
    paths: usize = 0,
    exponent_low: usize = 0,
    exponent_high: usize = 0,
    discarded: usize = 0,
    entries: u128 = 0,
};

pub fn zeros(a: A, n: usize) ![]Sum {
    const v = try a.alloc(Sum, n);
    @memset(v, .{});
    return v;
}

pub fn equal(a: A, x: []const Sum, y: []const Sum) !bool {
    if (x.len != y.len) return false;
    for (x, y) |u, v| {
        try u.validate();
        try v.validate();
        if (!try u.eql(a, v)) return false;
    }
    return true;
}

/// Split an exact difference into a high grid part and centered residue.
/// The same test is useful when a kept sum is a power of two plus many
/// adjacent negative digits.
pub fn separate(a: A, diff: *Sum, bits: i64) !Sum {
    if (bits <= 0) return error.InvalidPrecision;
    var low = try diff.centered(a, bits);
    errdefer low.deinit(a);
    if (!try low.small(a, bits)) return error.Inaccurate;
    try diff.append(a, low, true);
    if (!diff.divisible(bits)) return error.NotDivisible;
    return low;
}

pub const Change = struct {
    arena: std.heap.ArenaAllocator,
    parameters: Parameters,
    W: u128,
    U: u128,
    stats: Statistics,
    pieces: []Piece,
    input: []Sum,
    retained: []Sum,
    correction: []Sum,
    high: []Sum,
    low: []Sum,

    pub fn deinit(s: *Change) void {
        s.arena.deinit();
        s.* = undefined;
    }

    pub fn verify(s: Change, a: A, width: usize, terms: []const Descriptor, p: Parameters, W: u128, U: u128, max_ops: u128) !void {
        var expected = try evaluate(a, width, terms, p, W, U, max_ops);
        defer expected.deinit();
        try s.matches(a, expected);
    }

    pub fn matches(s: Change, a: A, expected: Change) !void {
        if (!std.meta.eql(s.parameters, expected.parameters) or s.W != expected.W or s.U != expected.U) return error.InvalidVolume;
        if (!std.meta.eql(s.stats, expected.stats) or s.pieces.len != expected.pieces.len) return error.InvalidCounts;
        for (s.pieces, expected.pieces) |x, y| {
            if (x.descriptor != y.descriptor or x.setting != y.setting or x.discard != y.discard or x.exponent != y.exponent or
                !try equal(a, x.group, y.group)) return error.InvalidPiece;
        }
        if (!try equal(a, s.input, expected.input) or !try equal(a, s.retained, expected.retained) or
            !try equal(a, s.correction, expected.correction) or !try equal(a, s.high, expected.high) or
            !try equal(a, s.low, expected.low)) return error.InvalidChange;
    }

    /// Optional executable sufficient certificate on each individual
    /// discarded product. Lean also admits general §13 wiring proofs.
    pub fn prices(s: Change, a: A, axes: usize) !usize {
        const frame = cost.Frame{ .rails = s.parameters.rails, .axes = axes, .denominator = 0 };
        const stride = try frame.width();
        if (s.input.len == 0 or s.input.len % stride != 0) return error.InvalidShape;
        var largest: usize = 0;
        for (s.pieces) |piece| if (piece.discard) {
            if (piece.group.len != s.input.len) return error.InvalidShape;
            var cover = try cost.cover(a, frame, piece.group);
            defer cover.deinit();
            largest = @max(largest, cover.cost.upper);
        };
        _ = try frame.gap(largest);
        return largest;
    }
};

fn within(n: usize, bits: u64) bool {
    return bits >= @bitSizeOf(usize) or n <= (@as(usize, 1) << @intCast(bits));
}

fn inspect(width: usize, terms: []const Descriptor, p: Parameters, w: Window, max_ops: u128) !Statistics {
    if (width == 0) return error.InvalidShape;
    var count = Statistics{ .entries = width };
    var products: usize = 0;
    for (terms) |d| {
        if (d.old.len % width != 0) return error.InvalidShape;
        count.paths = try math.add(usize, count.paths, d.old.len / width);
        count.entries = try math.add(u128, count.entries, d.old.len);
        products = try math.add(usize, products, d.settings.len);
        count.entries = try math.add(u128, count.entries, @as(u128, try math.add(usize, d.old.len, width)) * d.settings.len);
        if (count.entries > max_ops) return error.OperationBudgetExceeded;
        if (w.present(d.exponent)) {
            for (d.settings) |z| if (z.discard) {
                count.discarded += 1;
            };
        } else if (d.exponent < w.lower) count.exponent_low += 1 else count.exponent_high += 1;
        for (d.old) |v| if (v < -1 or v > 1) return error.NonUnitPath;
        for (d.settings) |z| {
            if (@abs(z.increment) > @as(u64, @intCast(w.max_increment))) return error.ExponentExceeded;
            try z.output.validate(d.old.len);
        }
    }
    if (!within(count.paths, @intCast(w.path_bits))) return error.PathCountExceeded;
    if (!within(products, p.descriptor_bits)) return error.DescriptorCountExceeded;
    if (count.entries > max_ops) return error.OperationBudgetExceeded;
    return count;
}

/// Evaluate with an independent bound on table visits. Inputs are
/// borrowed. Returned tensors and all grouped pieces own their digits.
pub fn evaluate(a: A, width: usize, terms: []const Descriptor, p: Parameters, W: u128, U: u128, max_ops: u128) !Change {
    const w = try p.window(W, U);
    const stats = try inspect(width, terms, p, w, max_ops);
    var pool = std.heap.ArenaAllocator.init(a);
    errdefer pool.deinit();
    const mem = pool.allocator();
    const input = try zeros(mem, width);
    const retained = try zeros(mem, width);
    const correction = try zeros(mem, width);
    const high = try zeros(mem, width);
    const low = try zeros(mem, width);
    var pieces: std.ArrayList(Piece) = .empty;
    for (terms, 0..) |d, id| {
        const present = w.present(d.exponent);
        const first = pieces.items.len;
        if (present) for (d.settings, 0..) |z, ix| {
            try pieces.append(mem, .{ .descriptor = id, .setting = ix, .discard = z.discard, .exponent = try math.add(i64, d.exponent, z.increment), .group = try zeros(mem, width) });
        };
        for (d.old, 0..) |v, i| {
            const x = i % width;
            const old = wide.Atom{ .m = v, .exp = d.exponent };
            try input[x].add(mem, old, false);
            if (!present) {
                const tail = if (d.exponent < w.lower) low else high;
                try tail[x].add(mem, old, false);
                continue;
            }
            var diff = try Sum.fromInt(a, v);
            defer diff.deinit(a);
            for (d.settings, pieces.items[first..]) |z, out| {
                try z.output.append(a, &diff, i, z.increment, true);
                try z.output.append(mem, &out.group[x], i, 0, false);
            }
            var small = try separate(a, &diff, w.routing_bits);
            defer small.deinit(a);
            try high[x].appendShifted(mem, diff, d.exponent, false);
            try low[x].appendShifted(mem, small, d.exponent, false);
        }
        for (pieces.items[first..]) |out| {
            const dst = if (out.discard) correction else retained;
            for (dst, out.group) |*sum, raw| try sum.appendShifted(mem, raw, out.exponent, false);
        }
    }
    for (input, retained, correction, high, low) |x, y, c, g, l| {
        if (!g.divisible(w.upper) or !try l.small(a, w.upper) or !c.divisible(-w.denominator))
            return error.InvalidPrecision;
        var diff = try x.clone(a);
        defer diff.deinit(a);
        for ([_]Sum{ y, c, g, l }) |term| try diff.append(a, term, true);
        if (diff.signum() != 0) return error.InvalidChange;
    }
    return .{ .arena = pool, .parameters = p, .W = W, .U = U, .stats = stats, .pieces = pieces.items, .input = input, .retained = retained, .correction = correction, .high = high, .low = low };
}

test "one signed height discards outside exponents before grouping and checks local precision" {
    const t = std.testing;
    const a = t.allocator;
    const p = Parameters{ .rails = 1, .path_rate = 2, .precision = 5003, .shift_rate = 10000, .descriptor_bits = 3 };
    const w = try p.window(2, 2);
    const entries = [_]i128{ 1, 1, 1, 1, -1, 0, 0, 0 };
    const one = [_]i128{ 1, 1, 1, 1, 0, 0, 0, 0 };
    const delta = [_]i128{ 0, 0, 0, 0, -1, 0, 0, 0 };
    const terms = [_]Descriptor{
        .{ .exponent = w.upper, .old = &.{ 1, 0, 0, 0 } },
        .{ .exponent = w.lower - 1, .old = &.{ 0, 1, 0, 0 } },
        .{ .exponent = -3, .old = &.{ 1, 1, 1, 1, -1, 0, 0, 0 }, .settings = &.{
            .{ .increment = 0, .discard = true, .output = .{ .small = &one } },
            .{ .increment = 0, .discard = false, .output = .{ .small = &delta } },
            .{ .increment = w.routing_bits, .discard = false, .output = .{ .small = &entries } },
            .{ .increment = -w.routing_bits, .discard = false, .output = .{ .small = &entries } },
        } },
    };
    var z = try evaluate(a, 4, &terms, p, 2, 2, 100);
    defer z.deinit();
    try t.expectEqual(4, z.stats.paths);
    try t.expectEqual(1, z.stats.discarded);
    try t.expectEqual(0, try z.prices(a, 1));
    try t.expectEqual(-3, z.correction[3].valuation().?);
    try t.expect(z.high[0].divisible(2048) and z.high[0].signum() != 0);
    try t.expect(try z.low[1].small(a, 2048));
    try z.verify(a, 4, &terms, p, 2, 2, 100);
    z.pieces[0].discard = false;
    try t.expectError(error.InvalidPiece, z.verify(a, 4, &terms, p, 2, 2, 100));
    try t.expectError(error.OperationBudgetExceeded, evaluate(a, 4, &terms, p, 2, 2, 20));
}

test "local errors cannot hide behind cancellation across cut paths" {
    const t = std.testing;
    const p = Parameters{ .rails = 1, .path_rate = 1, .precision = 5002, .shift_rate = 1, .descriptor_bits = 1 };
    try t.expectError(error.Inaccurate, evaluate(t.allocator, 1, &.{.{ .old = &.{ 1, -1 }, .exponent = 0 }}, p, 1, 1, 5));
    try t.expectError(error.PathCountExceeded, evaluate(t.allocator, 1, &.{.{ .old = &.{ 1, 0, 1 }, .exponent = 0 }}, p, 1, 1, 10));
    try t.expectError(error.NonUnitPath, evaluate(t.allocator, 1, &.{.{ .old = &.{2}, .exponent = 0 }}, p, 1, 1, 10));
}
