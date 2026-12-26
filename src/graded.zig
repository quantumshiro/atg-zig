//! Two-stage grading for §8. The support of Y, the squared Frobenius
//! norm of L, both cutoffs and the retained sum use exact dyadics.
//! A norm bound on the low tail is a statement about the whole tensor.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const wide = @import("wide.zig");
const Sum = wide.Sum;
const batch = @import("template_batch.zig");
pub const Entry = batch.Entry;
pub const Expansion = batch.Expansion;

pub const Row = struct {
    one: bool,
    value: Entry,
};

pub const Grid = struct {
    /// Z and L have denominators dividing 2^B. G is a multiple of 2^Q.
    B: u64,
    Q: u64,

    fn validate(g: Grid, row: Row) !void {
        if (g.Q == 0) return error.InvalidPrecision;
        const b = math.cast(i64, g.B) orelse return error.Overflow;
        const q = math.cast(i64, g.Q) orelse return error.Overflow;
        if (!row.value.z.divisible(-b) or !row.value.low.divisible(-b) or !row.value.high.divisible(q)) return error.NotDivisible;
    }
};

pub const Part = enum { keep, norm_error, divisible_error };
pub const Window = struct {
    n: u32,
    precision: u32,
    cut: batch.Cut,
    /// Null for absolute error alone.
    height: ?u64,

    pub fn classify(w: Window, low: u32, high: u32) !Part {
        if (low > w.n or high > w.n - low) return error.InvalidMultiplicity;
        if (low > w.cut.low) return .norm_error;
        if (high > w.cut.high) return .divisible_error;
        return .keep;
    }
};

/// Given ε ≥ ‖L‖/‖Y‖, keep low counts j with j < q + n log₂(1+3ε).
/// The strict comparison uses an exact power, including at equality.
/// For G counts k keep k(B+Q) < Bn+q. Both cutoffs include their
/// endpoint. The low test always takes precedence.
pub fn window(a: Allocator, n: u32, q: u32, epsilon: Sum, grid: ?Grid) !Window {
    if (n == 0 or q == 0 or epsilon.signum() < 0) return error.InvalidParameter;
    var out = Window{ .n = n, .precision = q, .cut = .{ .low = n, .high = n }, .height = null };
    if (grid) |g| {
        if (g.Q == 0) return error.InvalidPrecision;
        const h = try math.mul(u64, g.B, n);
        const k = (@as(u128, h) + q - 1) / (@as(u128, g.Q) + g.B);
        out.cut.high = @intCast(@min(n, k));
        out.height = h;
    }
    if (q > n) return out;
    if (epsilon.signum() == 0) {
        out.cut.low = q - 1;
        return out;
    }
    var factor = try Sum.fromInt(a, @as(u8, 1));
    defer factor.deinit(a);
    for (0..3) |_| try factor.append(a, epsilon, false);
    if (factor.logFloor().? >= 1) return out;
    var power = try factor.pow(a, n);
    defer power.deinit(a);
    const f = power.logFloor().?;
    const exact = try power.atMostPower(a, f);
    const end = @as(i128, f) + q - @as(i128, @intFromBool(exact));
    out.cut.low = @intCast(@min(end, n));
    return out;
}

/// Validate the entire base tensor once. Rows are borrowed, in any fixed
/// order. Each output entry is addressed by a word in these row indices.
pub const Plan = struct {
    rows: []const Row,
    support: usize,
    bounds: Window,

    pub fn init(a: Allocator, rows: []const Row, n: u32, q: u32, epsilon: Sum, grid: ?Grid) !Plan {
        var support: usize = 0;
        var energy = Sum{};
        defer energy.deinit(a);
        for (rows) |row| {
            if (grid) |g| {
                try g.validate(row);
            } else if (row.value.high.signum() != 0) return error.UnexpectedHigh;
            var total = try row.value.total(a);
            defer total.deinit(a);
            if (row.one) {
                support += 1;
                try total.add(a, .{ .m = 1, .exp = 0 }, true);
            }
            if (total.signum() != 0) return error.IncorrectIdentity;
            var sq = try row.value.low.mul(a, row.value.low);
            defer sq.deinit(a);
            try energy.append(a, sq, false);
        }
        if (support == 0) return error.ZeroIdeal;
        var bound = try epsilon.mul(a, epsilon);
        defer bound.deinit(a);
        var mass = try Sum.fromInt(a, support);
        defer mass.deinit(a);
        var reference = try bound.mul(a, mass);
        defer reference.deinit(a);
        try energy.append(a, reference, true);
        if (energy.signum() > 0) return error.Inaccurate;
        return .{ .rows = rows, .support = support, .bounds = try window(a, n, q, epsilon, grid) };
    }

    /// Compute all three parts of one entry without expanding 3^n words.
    pub fn evaluate(p: Plan, a: Allocator, word: []const usize, max_states: usize) !Expansion {
        if (word.len != p.bounds.n) return error.InvalidShape;
        const factors = try a.alloc(batch.Factor, word.len);
        defer a.free(factors);
        for (factors, word) |*f, i| {
            if (i >= p.rows.len) return error.IndexOutOfRange;
            const row = p.rows[i];
            f.* = .{ .width = 1, .demand = @intFromBool(row.one), .value = row.value };
        }
        var out = try batch.expand(a, factors, p.bounds.cut, max_states);
        errdefer out.deinit(a);
        if (!out.value.high.divisible(p.bounds.precision)) return error.NotDivisible;
        if (p.bounds.height) |h| {
            if (h <= math.maxInt(i64) and !out.value.low.divisible(-@as(i64, @intCast(h)))) return error.NotDivisible;
        }
        return out;
    }
};

fn makeRow(a: Allocator, one: bool, l: i128, h: i128) !Row {
    var v = Entry{};
    errdefer v.deinit(a);
    try v.low.add(a, .{ .m = l, .exp = -5 }, false);
    try v.high.add(a, .{ .m = h, .exp = 32 }, false);
    if (one) try v.z.add(a, .{ .m = 1, .exp = 0 }, false);
    try v.z.append(a, v.high, true);
    try v.z.append(a, v.low, true);
    return .{ .one = one, .value = v };
}

test "both error cuts checked by full tensor power and independent word expansion" {
    const a = std.testing.allocator;
    var u = try makeRow(a, true, 1, 1);
    defer u.value.deinit(a);
    var v = try makeRow(a, false, -1, -1);
    defer v.value.deinit(a);
    var eps = try Sum.fromAtom(a, .{ .m = 1, .exp = -4 });
    defer eps.deinit(a);
    const rows = [_]Row{ u, v };
    const g = Grid{ .B = 5, .Q = 32 };
    const p = try Plan.init(a, &rows, 3, 1, eps, g);
    try std.testing.expectEqual(1, p.bounds.cut.low);
    try std.testing.expectEqual(0, p.bounds.cut.high);
    var total = Sum{};
    defer total.deinit(a);
    for (0..8) |m| {
        const word = [_]usize{ m / 4, (m / 2) % 2, m % 2 };
        var result = try p.evaluate(a, &word, 16);
        defer result.deinit(a);
        var brute = Entry{};
        defer brute.deinit(a);
        for (0..27) |code| {
            var key = code;
            var low: u32 = 0;
            var high: u32 = 0;
            var prod = try Sum.fromInt(a, @as(u8, 1));
            defer prod.deinit(a);
            for (word) |i| {
                const x = rows[i].value;
                const f = switch (key % 3) {
                    0 => x.z,
                    1 => blk: {
                        low += 1;
                        break :blk x.low;
                    },
                    else => blk: {
                        high += 1;
                        break :blk x.high;
                    },
                };
                key /= 3;
                const next = try prod.mul(a, f);
                prod.deinit(a);
                prod = next;
            }
            const part = if (low >= 2) &brute.low else if (high >= 1) &brute.high else &brute.z;
            try part.append(a, prod, false);
        }
        inline for (.{ "low", "high", "z" }) |name| try std.testing.expect(try @field(brute, name).eql(a, @field(result.value, name)));
        var sq = try result.value.low.pow(a, 2);
        defer sq.deinit(a);
        try total.append(a, sq, false);
    }
    try std.testing.expect(try total.atMostPower(a, -2));
    try std.testing.expectError(error.Inaccurate, Plan.init(a, &rows, 3, 1, u.value.low, g));
    try std.testing.expectError(error.UnexpectedHigh, Plan.init(a, &rows, 3, 1, eps, null));
    try std.testing.expectError(error.NotDivisible, Plan.init(a, &rows, 3, 1, eps, .{ .B = 4, .Q = 32 }));
}

test "strict endpoint, absolute-only split and exponents much wider than native integers" {
    const a = std.testing.allocator;
    const z = Sum{};
    const exact = try window(a, 4, 2, z, .{ .B = 0, .Q = 1 });
    try std.testing.expectEqual(Part.norm_error, try exact.classify(2, 2));
    try std.testing.expectEqual(Part.divisible_error, try exact.classify(1, 2));
    try std.testing.expectEqual(Part.keep, try exact.classify(1, 1));
    var small = try Sum.fromAtom(a, .{ .m = 1, .exp = -1_000_000 });
    defer small.deinit(a);
    const w = try window(a, 4, 2, small, null);
    try std.testing.expectEqual(2, w.cut.low);
    var row = try makeRow(a, true, 1, 0);
    defer row.value.deinit(a);
    const rows = [_]Row{row};
    const p = try Plan.init(a, &rows, 3, 1, row.value.low, null);
    var prod = try p.evaluate(a, &.{ 0, 0, 0 }, 16);
    defer prod.deinit(a);
    try std.testing.expectEqual(0, prod.value.high.signum());
    try std.testing.expect(try prod.value.low.small(a, 1));
}
