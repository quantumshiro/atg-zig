//! Repeat a finite signed dictionary with two simultaneous errors.
//! The sufficient bounds are those of Paper.Digit.repeat_test and
//! Paper.Sparse.count. All exponents in Plan are bit counts.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const wide = @import("wide.zig");
const Sum = wide.Sum;
const Family = @import("comparison.zig").Family;

fn bits(x: anytype) u32 {
    return if (x < 2) 0 else @bitSizeOf(@TypeOf(x)) - @as(u32, @clz(x - 1));
}

/// A checked, borrowed view. Keep rows, target and scalars unchanged.
pub const Block = struct {
    family: Family,
    scalars: []const wide.Atom,
    precision: i64,
    q: u32,

    pub fn init(a: Allocator, f: Family, scalars: []const wide.Atom, precision: i64) !Block {
        if (f.rows.data.len != try math.mul(usize, f.rows.rows, f.rows.cols)) return error.InvalidShape;
        _ = try math.add(usize, f.rows.rows, f.target.len);
        _ = try f.check(a, scalars, precision);
        var q = @max(bits(f.target.len), bits(scalars.len));
        for (f.target) |x| q = @max(q, bits(@abs(x)));
        for (scalars, 0..) |s, i| {
            for (f.rows.row(i)) |x| q = @max(q, bits(@abs(@as(i256, s.m) * x)));
        }
        return .{ .family = f, .scalars = scalars, .precision = precision, .q = q };
    }

    /// One integral atom of the repeated dictionary. The scalar's
    /// mantissa is part of the atom, while its exponent is kept separate.
    pub fn atom(self: Block, row: usize, coord: usize) !i256 {
        if (coord >= self.family.target.len) return error.InvalidIndex;
        if (row < self.scalars.len)
            return @as(i256, self.scalars[row].m) * self.family.rows.get(row, coord);
        if (row - self.scalars.len >= self.family.target.len) return error.InvalidIndex;
        return @intFromBool(row - self.scalars.len == coord);
    }

    /// t=0 chooses the largest permitted denominator for the fraction
    /// of coordinate slots. required_bits is per block. A failure here
    /// only means this estimate cannot certify the requested parameters.
    pub fn plan(self: Block, copies: u64, t: u64, required_bits: u32) !Plan {
        if (copies == 0) return error.InvalidParameter;
        const h = @max(self.q * 2 + 2, required_bits);
        const available: u64 = @intCast(self.precision);
        const limit = available / (20 * @as(u64, h));
        const ratio = if (t == 0) limit else t;
        if (ratio == 0 or ratio > limit) return error.InsufficientPrecision;
        const log_x: u64 = bits(self.family.target.len);
        const a: u32 = @intCast(@max(bits(self.scalars.len), try math.divCeil(u64, log_x, ratio)));
        return .{
            .block = self,
            .copies = copies,
            .t = ratio,
            .a = a,
            .h = h,
            .max_coordinates = copies / ratio,
            .test_bits = @as(u128, copies) * h,
            .selector_bits = @as(u128, copies) * (2 * a + 1),
        };
    }

    /// Separate low, middle and high terms at one coordinate. The
    /// reduced quotient omits terms whose exponents already reach k.
    pub fn split(self: Block, a: Allocator, coord: usize) !Layers {
        if (coord >= self.family.target.len) return error.InvalidIndex;
        var fraction = Sum{};
        defer fraction.deinit(a);
        var middle = Sum{};
        errdefer middle.deinit(a);
        for (self.scalars, 0..) |s, i| {
            if (s.exp >= self.precision) continue;
            var x = try Sum.fromInt(a, try self.atom(i, coord));
            defer x.deinit(a);
            var term = try x.shifted(a, s.exp, false);
            defer term.deinit(a);
            try (if (s.exp < 0) &fraction else &middle).append(a, term, false);
        }
        var diff = try Sum.fromInt(a, self.family.target[coord]);
        defer diff.deinit(a);
        try diff.append(a, middle, true);
        try diff.append(a, fraction, true);
        var low = try diff.residue(a, self.precision);
        errdefer low.deinit(a);
        if (!try low.small(a, self.precision)) return error.Inaccurate;
        try diff.append(a, low, true);
        var quotient = try diff.shifted(a, -@as(i128, self.precision), false);
        errdefer quotient.deinit(a);
        try fraction.append(a, low, false);
        if (!fraction.divisible(0) or !quotient.divisible(0)) return error.NotIntegral;
        const unit_layer = fraction;
        fraction = .{};
        return .{ .allocator = a, .precision = self.precision, .unit = unit_layer, .low = low, .middle = middle, .quotient = quotient };
    }
};

/// target = unit + middle + 2^precision * quotient. The low error
/// has already been included in unit. All three layers are integral.
pub const Layers = struct {
    allocator: Allocator,
    precision: i64,
    unit: Sum,
    middle: Sum,
    quotient: Sum,
    low: Sum,

    pub fn deinit(l: *Layers) void {
        inline for (.{ &l.unit, &l.middle, &l.quotient, &l.low }) |s| s.deinit(l.allocator);
    }
    pub fn recover(l: Layers) !Sum {
        var v = try l.quotient.shifted(l.allocator, l.precision, false);
        errdefer v.deinit(l.allocator);
        try v.append(l.allocator, l.unit, false);
        try v.append(l.allocator, l.middle, false);
        return v;
    }
};

pub const Plan = struct {
    block: Block,
    copies: u64,
    t: u64,
    a: u32,
    h: u32,
    max_coordinates: u64,
    test_bits: u128,
    selector_bits: u128,

    pub fn valid(self: Plan, word: []const usize) bool {
        if (word.len != self.copies) return false;
        var count: usize = 0;
        for (word) |j| {
            if (j >= self.block.scalars.len) {
                if (j - self.block.scalars.len >= self.block.family.target.len) return false;
                count += 1;
            }
        }
        return count <= self.max_coordinates;
    }

    /// Streaming enumeration. The caller provides one position per copy.
    pub fn words(self: Plan, storage: []usize) !Iterator {
        if (storage.len != self.copies) return error.InvalidShape;
        @memset(storage, 0);
        return .{ .plan = self, .word = storage, .done = !self.valid(storage) };
    }

    /// Evaluate a single coordinate of one word without forming a tensor power.
    pub fn entry(self: Plan, a: Allocator, word: []const usize, coords: []const usize) !Sum {
        if (!self.valid(word)) return error.InvalidWord;
        if (coords.len != self.copies) return error.InvalidShape;
        var out = try Sum.fromInt(a, @as(i8, 1));
        errdefer out.deinit(a);
        for (word, coords) |j, x| {
            var term = try Sum.fromInt(a, try self.block.atom(j, x));
            defer term.deinit(a);
            const next = try out.mul(a, term);
            out.deinit(a);
            out = next;
        }
        return out;
    }
};

pub const Iterator = struct {
    plan: Plan,
    word: []usize,
    first: bool = true,
    done: bool = false,

    /// Row indices come first, then one index per coordinate vector.
    /// The returned slice is overwritten on the following call.
    pub fn next(self: *Iterator) ?[]const usize {
        if (self.done) return null;
        if (self.first) {
            self.first = false;
            return self.word;
        }
        const rows = self.plan.block.scalars.len;
        const alphabet = rows + self.plan.block.family.target.len;
        var i = self.word.len;
        while (i > 0) {
            i -= 1;
            self.word[i] += 1;
            if (self.word[i] < alphabet and self.plan.valid(self.word)) return self.word;
            // Remaining symbols at this position can only add exceptions.
            self.word[i] = 0;
        }
        self.done = true;
        return null;
    }
};

const Matrix = @import("matrix.zig").Matrix;

test "two errors survive the block test and sparse words agree with exhaustive enumeration" {
    const a = std.testing.allocator;
    var rows = try Matrix(i64).fromSlice(a, 3, 2, &.{ 1, -1, 1, -1, 1, -1 });
    defer rows.deinit();
    const f: Family = .{ .rows = rows, .target = &.{ 1, -1 } };
    const data = [_]wide.Atom{ .{ .m = 1, .exp = 0 }, .{ .m = 1, .exp = -240 }, .{ .m = 1, .exp = 240 } };
    const b = try Block.init(a, f, &data, 240);
    try std.testing.expectEqual(2, b.q);
    const p = try b.plan(5, 0, 0);
    try std.testing.expectEqual(2, p.t);
    try std.testing.expectEqual(30, p.test_bits);
    try std.testing.expectEqual(25, p.selector_bits);
    try std.testing.expectError(error.InsufficientPrecision, b.plan(5, 3, 0));
    try std.testing.expectError(error.InsufficientPrecision, b.plan(5, 2, 7));
    try std.testing.expectError(error.InvalidParameter, b.plan(0, 1, 0));
    try std.testing.expectError(error.Inaccurate, Block.init(a, f, &data, 241));
    var space: [5]usize = undefined;
    var iter = try p.words(&space);
    var count: usize = 0;
    for (0..3125) |index| {
        var word: [5]usize = undefined;
        var n = index;
        var exceptions: usize = 0;
        for (0..5) |j| {
            word[4 - j] = n % 5;
            exceptions += @intFromBool(n % 5 >= 3);
            n /= 5;
        }
        if (exceptions > 2) continue;
        try std.testing.expectEqualSlices(usize, &word, iter.next().?);
        count += 1;
    }
    try std.testing.expectEqual(2133, count);
    try std.testing.expect(iter.next() == null and iter.next() == null);
    var value = try p.entry(a, &.{ 0, 1, 2, 3, 4 }, &.{ 0, 1, 0, 0, 1 });
    defer value.deinit(a);
    try std.testing.expectEqual(-1, value.signum());
    try std.testing.expectError(error.InvalidWord, p.entry(a, &.{ 0, 1, 3, 3, 4 }, &.{ 0, 1, 0, 0, 1 }));
    try std.testing.expectError(error.InvalidIndex, p.entry(a, &.{ 0, 1, 2, 3, 4 }, &.{ 0, 1, 0, 0, 2 }));
    const huge = try b.plan(math.maxInt(u64), 2, 0);
    try std.testing.expectEqual(6 * @as(u128, math.maxInt(u64)), huge.test_bits);
}

fn checkSplit(a: Allocator) !void {
    var rows = try Matrix(i64).fromSlice(a, 5, 1, &.{ 3, 1, 1, -1, 1 });
    defer rows.deinit();
    const f: Family = .{ .rows = rows, .target = &.{3} };
    const data = [_]wide.Atom{
        .{ .m = 2, .exp = -1 },
        .{ .m = 1, .exp = 999 },
        .{ .m = 1, .exp = 999 },
        .{ .m = 1, .exp = -1000 },
        .{ .m = 1, .exp = 1_000_000_000_000 },
    };
    const b = try Block.init(a, f, &data, 1000);
    var l = try b.split(a, 0);
    defer l.deinit();
    var y = try l.recover();
    defer y.deinit(a);
    try std.testing.expectEqual(3, (try y.toDyadic()).m);
    try std.testing.expectEqual(3, (try l.unit.toDyadic()).m);
    try std.testing.expectEqual(-1, (try l.quotient.toDyadic()).m);
    try std.testing.expectEqual(1000, l.middle.valuation().?);
    try std.testing.expectEqual(-1000, l.low.valuation().?);
}

test "integral layers absorb huge exponents without expanding intervening zeros" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, checkSplit, .{});
}

test "mantissa times restriction can exceed i128 and zero alphabets are legal" {
    const a = std.testing.allocator;
    var r = try Matrix(i64).fromSlice(a, 1, 1, &.{math.minInt(i64)});
    defer r.deinit();
    const b = try Block.init(a, .{ .rows = r, .target = &.{0} }, &.{.{ .m = math.minInt(i128), .exp = 10_000 }}, 10_000);
    try std.testing.expectEqual(190, b.q);
    try std.testing.expectEqual(@as(i256, 1) << 190, try b.atom(0, 0));
    const p = try b.plan(2, 1, 0);
    var val = try p.entry(a, &.{ 0, 0 }, &.{ 0, 0 });
    defer val.deinit(a);
    try std.testing.expectEqual(380, val.valuation().?);
    var zero = try Matrix(i64).init(a, 0, 1);
    defer zero.deinit();
    const bz = try Block.init(a, .{ .rows = zero, .target = &.{0} }, &.{}, 1000);
    var storage: [2]usize = undefined;
    var none = try (try bz.plan(2, 2, 0)).words(&storage);
    try std.testing.expect(none.next() == null);
    var all = try (try bz.plan(2, 1, 0)).words(&storage);
    try std.testing.expectEqualSlices(usize, &.{ 0, 0 }, all.next().?);
    try std.testing.expect(all.next() == null);
}
