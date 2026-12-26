//! Construct finite wire templates (§5.10) from a dictionary of signed
//! restrictions. Different rows can use different tensor formats.
//! The exact pivot solve proposes coefficients. Every output, including
//! every non-pivot coordinate, is then checked at both precisions.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const template = @import("template.zig");
const Budget = template.Budget;
const Correction = template.Correction;
const Matrix = @import("matrix.zig").Matrix;
const Tensor = @import("tensor.zig").Tensor;
const Q = @import("algebra.zig").Rational;
const wide = @import("wide.zig");
const Sum = wide.Sum;
const layout = @import("layout.zig");

pub const Row = struct {
    /// A preassembled product of alternatives on the same sites as the demand.
    source: Tensor(i64),
    local: []const Matrix(i64),
    /// The number of alternatives in this product.
    width: u32,

    fn evaluate(row: Row, a: A, demand: Tensor(i64), width: u32) !Tensor(i64) {
        if (row.width > width) return error.WidthExceeded;
        if (row.source.dims.len != demand.dims.len or row.local.len != demand.dims.len or
            row.source.data.len != try layout.size(row.source.dims)) return error.InvalidShape;
        for (row.source.data) |v| if (v < -1 or v > 1) return error.InvalidSupply;
        if (row.width == 0 and (row.source.data.len != 1 or row.source.data[0] != 1)) return error.InvalidSupply;
        for (row.local, row.source.dims, demand.dims) |m, from, to| {
            if (m.rows != to or m.cols != from or m.data.len != try math.mul(usize, from, to)) return error.InvalidShape;
            for (m.data) |v| if (v < -1 or v > 1) return error.InvalidDigit;
        }
        return row.source.restrict(a, row.local);
    }
};

/// The sign is absorbed into one signed local map during expansion.
pub const Term = struct { row: usize, sign: i8, exponent: i32 };
pub const Limits = struct {
    /// Generating the binary expansion of non-dyadic rationals may take
    /// every position down to the bottom of the window.
    divisions: usize = 65536,
    /// Includes ordinary terms and the two correction streams.
    digits: usize = 65536,
};

fn fits(n: usize, bits: u32) bool {
    return bits >= @bitSizeOf(usize) or n <= @as(usize, 1) << @intCast(bits);
}

fn digit(s: i8) !void {
    if (s != 1 and s != -1) return error.InvalidDigit;
}

pub fn evaluateRows(a: A, demand: Tensor(i64), rows: []const Row, width: u32) !Matrix(i64) {
    if (demand.dims.len == 0 or demand.data.len != try layout.size(demand.dims)) return error.InvalidShape;
    for (demand.data) |x| if (x < -1 or x > 1) return error.InvalidDemand;
    var data = try Matrix(i64).init(a, demand.data.len, rows.len);
    errdefer data.deinit();
    for (rows, 0..) |r, j| {
        var image = try r.evaluate(a, demand, width);
        defer image.deinit();
        for (image.data, 0..) |v, i| data.set(i, j, v);
    }
    return data;
}

pub const Entry = struct {
    z: Sum = .{},
    high: Sum = .{},
    low: Sum = .{},

    pub fn deinit(t: *Entry, a: A) void {
        t.z.deinit(a);
        t.high.deinit(a);
        t.low.deinit(a);
    }

    pub fn total(t: Entry, a: A) !Sum {
        var v = try t.z.clone(a);
        errdefer v.deinit(a);
        try v.append(a, t.high, false);
        try v.append(a, t.low, false);
        return v;
    }
    pub fn verify(t: Entry, a: A, x: i64, budget: Budget) !void {
        const r = try budget.range();
        if (x < -1 or x > 1) return error.InvalidDemand;
        if (!t.high.divisible(r.high) or !t.low.divisible(r.bottom) or !t.z.divisible(r.bottom)) return error.NotDivisible;
        if (!try t.low.small(a, r.low)) return error.Inaccurate;
        var residual = try t.total(a);
        defer residual.deinit(a);
        try residual.add(a, .{ .m = x, .exp = 0 }, true);
        if (residual.signum() != 0) return error.IncorrectIdentity;
    }
};

pub const Proof = struct {
    allocator: A,
    terms: []Term,
    high: []Correction,
    low: []Correction,

    pub fn deinit(p: *Proof) void {
        p.allocator.free(p.terms);
        p.allocator.free(p.high);
        p.allocator.free(p.low);
        p.* = undefined;
    }

    fn checkSizes(p: Proof, r: Budget.Range, b: Budget, count: usize, length: usize) !void {
        if (!fits(p.terms.len, b.selector_bits)) return error.CopyBudgetExceeded;
        if (!fits(p.high.len, r.error_bits) or !fits(p.low.len, r.error_bits)) return error.CorrectionBudget;
        for (p.terms) |t| {
            if (t.row >= count) return error.InvalidIndex;
            try digit(t.sign);
            if (t.exponent < r.bottom or t.exponent >= r.high) return error.OrdinaryExponent;
        }
        for ([_][]const Correction{ p.high, p.low }, 0..) |items, i| for (items) |c| {
            if (c.index >= length) return error.InvalidIndex;
            try digit(c.sign);
            const min = if (i == 0) r.high else r.bottom;
            const max = if (i == 0) r.top else -r.low;
            if (c.exponent < min or c.exponent > max) return error.CorrectionExponent;
        };
    }

    /// Replay one output coordinate from the exported descriptors.
    pub fn at(p: Proof, a: A, rows: Matrix(i64), index: usize) !Entry {
        if (index >= rows.rows) return error.InvalidIndex;
        var t = Entry{};
        errdefer t.deinit(a);
        try ordinary(&t.z, a, rows, index, p.terms);
        for (p.high) |c| if (c.index == index) {
            try t.high.add(a, .{ .m = c.sign, .exp = c.exponent }, false);
        };
        for (p.low) |c| if (c.index == index) {
            try t.low.add(a, .{ .m = c.sign, .exp = c.exponent }, false);
        };
        return t;
    }

    pub fn verify(p: Proof, a: A, demand: Tensor(i64), rows: []const Row, budget: Budget) !void {
        try p.checkSizes(try budget.range(), budget, rows.len, demand.data.len);
        var values = try evaluateRows(a, demand, rows, budget.width);
        defer values.deinit();
        for (demand.data, 0..) |x, i| {
            var t = try p.at(a, values, i);
            defer t.deinit(a);
            try t.verify(a, x, budget);
        }
    }
};

fn ordinary(v: *Sum, a: A, m: Matrix(i64), i: usize, terms: []const Term) !void {
    for (terms) |t| {
        if (t.row >= m.cols) return error.InvalidIndex;
        try digit(t.sign);
        try v.add(a, .{ .m = m.get(i, t.row), .exp = t.exponent }, t.sign < 0);
    }
}

fn consume(n: *usize) !void {
    if (n.* == 0) return error.ResourceLimit;
    n.* -= 1;
}

// Long division with an exact remainder. Round half away from zero.
// A dyadic with a very short expansion never scans the unused positions.
fn rounded(a: A, v: Q, bottom: i32, limit: *usize) !Sum {
    const n = @abs(v.num);
    const den: u128 = @intCast(v.den);
    const whole = n / den;
    var out = try Sum.fromInt(a, whole);
    errdefer out.deinit(a);
    var rem = n % den;
    var e: i32 = 0;
    while (rem != 0 and e > bottom) {
        try consume(limit);
        e -= 1;
        rem *= 2;
        if (rem >= den) {
            rem -= den;
            try out.add(a, .{ .m = 1, .exp = e }, false);
        }
    }
    if (rem * 2 >= den) try out.add(a, .{ .m = 1, .exp = e }, false);
    if (v.num < 0) for (out.digits.items) |*d| {
        d.sign = -d.sign;
    };
    return out;
}

fn corrections(a: A, out: *std.ArrayList(Correction), idx: usize, x: Sum, bottom: i32, top: i32, bits: u32, left: *usize) !void {
    var c = try x.canonical(a);
    defer c.deinit(a);
    for (c.digits.items) |d| {
        if (d.exp < bottom or d.exp > top) return error.CorrectionExponent;
        if (!fits(out.items.len + 1, bits)) return error.CorrectionBudget;
        try consume(left);
        try out.append(a, .{ .index = idx, .sign = d.sign, .exponent = @intCast(d.exp) });
    }
}

/// Generate a finite certificate by solving a nonsingular minor, rounding
/// once and checking the remainder on every coordinate. A failed pivot
/// choice does not rule out other dictionaries or other coefficients.
pub fn solve(a: A, demand: Tensor(i64), rows: []const Row, budget: Budget, limits: Limits) !Proof {
    const r = try budget.range();
    var values = try evaluateRows(a, demand, rows, budget.width);
    defer values.deinit();
    var matrix = try Matrix(Q).init(a, values.rows, values.cols);
    defer matrix.deinit();
    for (matrix.data, values.data) |*q, x| q.* = Q.int(x);
    var piv = try matrix.pivots(a);
    defer piv.deinit();
    var minor = try piv.minor(a, matrix);
    defer minor.deinit();
    var target = try Matrix(Q).init(a, piv.count, 1);
    defer target.deinit();
    for (target.data, piv.rows[0..piv.count]) |*q, i| q.* = Q.int(demand.data[i]);
    var sol = try minor.solve(a, target);
    defer sol.deinit();
    var terms: std.ArrayList(Term) = .empty;
    defer terms.deinit(a);
    var left = limits;
    for (sol.data, piv.cols[0..piv.count]) |v, j| {
        var raw = try rounded(a, v, r.bottom, &left.divisions);
        defer raw.deinit(a);
        var c = try raw.canonical(a);
        defer c.deinit(a);
        for (c.digits.items) |d| {
            if (d.exp >= r.high) continue;
            if (d.exp < r.bottom) return error.OrdinaryExponent;
            if (!fits(terms.items.len + 1, budget.selector_bits)) return error.CopyBudgetExceeded;
            try consume(&left.digits);
            try terms.append(a, .{ .row = j, .sign = d.sign, .exponent = @intCast(d.exp) });
        }
    }
    var high: std.ArrayList(Correction) = .empty;
    defer high.deinit(a);
    var low: std.ArrayList(Correction) = .empty;
    defer low.deinit(a);
    for (demand.data, 0..) |x, i| {
        var z = Sum{};
        defer z.deinit(a);
        try ordinary(&z, a, values, i, terms.items);
        var residual = try Sum.fromInt(a, x);
        defer residual.deinit(a);
        try residual.append(a, z, true);
        var l = try residual.residue(a, r.high);
        defer l.deinit(a);
        if (!try l.small(a, r.low)) return error.Inaccurate;
        try residual.append(a, l, true);
        try corrections(a, &high, i, residual, r.high, r.top, r.error_bits, &left.digits);
        try corrections(a, &low, i, l, r.bottom, -r.low, r.error_bits, &left.digits);
    }
    const z = try terms.toOwnedSlice(a);
    errdefer a.free(z);
    const g = try high.toOwnedSlice(a);
    errdefer a.free(g);
    return .{ .allocator = a, .terms = z, .high = g, .low = try low.toOwnedSlice(a) };
}

fn mixed(a: A, mutate: bool) !void {
    const t = std.testing;
    var demand = try Tensor(i64).fromSlice(a, &.{ 2, 1 }, &.{ 1, 0 });
    defer demand.deinit();
    var supply = try Tensor(i64).init(a, &.{ 32, 32 });
    defer supply.deinit();
    for (0..32) |i| supply.data[33 * i] = 1;
    var left = try Matrix(i64).init(a, 2, 32);
    defer left.deinit();
    @memset(left.row(0)[0..3], 1);
    @memset(left.row(1)[0..24], 1);
    var right = try Matrix(i64).init(a, 1, 32);
    defer right.deinit();
    @memset(right.data, 1);
    const rows = [_]Row{.{ .source = supply, .local = &.{ left, right }, .width = 1 }};
    const b = Budget{ .width = 3, .low = 1, .high = 1, .extra = 2, .selector_bits = 3 };
    var p = try solve(a, demand, &rows, b, .{});
    defer p.deinit();
    try p.verify(a, demand, &rows, b);
    try t.expectEqualSlices(Correction, &.{.{ .index = 1, .sign = -1, .exponent = 3 }}, p.high);
    try t.expectEqualSlices(Correction, &.{ .{ .index = 0, .sign = -1, .exponent = -9 }, .{ .index = 1, .sign = -1, .exponent = -6 } }, p.low);
    if (!mutate) return;
    p.low[1].sign = 1;
    try t.expectError(error.IncorrectIdentity, p.verify(a, demand, &rows, b));
}
test "the pivot value needs thirds and a non-pivot value needs both corrections" {
    try mixed(std.testing.allocator, true);
    try std.testing.checkAllAllocationFailures(std.testing.allocator, mixed, .{false});
}
test "a singular dictionary with unequal source formats omits dependent columns" {
    const a = std.testing.allocator;
    var d = try Tensor(i64).fromSlice(a, &.{ 1, 2 }, &.{ 1, -1 });
    defer d.deinit();
    var x = try Tensor(i64).fromSlice(a, &.{ 1, 1 }, &.{1});
    defer x.deinit();
    var m = try Matrix(i64).fromSlice(a, 1, 1, &.{1});
    defer m.deinit();
    var u = try Matrix(i64).fromSlice(a, 2, 1, &.{ 1, 0 });
    defer u.deinit();
    var id = try Matrix(i64).identity(a, 2);
    defer id.deinit();
    const first = Row{ .source = x, .local = &.{ m, u }, .width = 0 };
    const rows = [_]Row{ first, first, .{ .source = d, .local = &.{ m, id }, .width = 1 } };
    const b = Budget{ .width = 3, .low = 100000000, .high = 99999999, .extra = 2, .selector_bits = 1 };
    var p = try solve(a, d, &rows, b, .{ .divisions = 0 });
    defer p.deinit();
    try p.verify(a, d, &rows, b);
    try std.testing.expectEqualSlices(Term, &.{.{ .row = 2, .sign = 1, .exponent = 0 }}, p.terms);
    try std.testing.expectError(error.Inaccurate, solve(a, d, rows[0..2], b, .{}));
    try std.testing.expectError(error.ResourceLimit, solve(a, d, &rows, b, .{ .digits = 0 }));
    p.terms[0].exponent = 299999997;
    try std.testing.expectError(error.OrdinaryExponent, p.verify(a, d, &rows, b));
    id.set(1, 1, 2);
    try std.testing.expectError(error.InvalidDigit, solve(a, d, &rows, b, .{}));
}

test "wire rounding spends steps only on fractional digits and stops on limits" {
    const a = std.testing.allocator;
    var limit: usize = 1;
    try std.testing.expectError(error.ResourceLimit, rounded(a, try Q.init(-1, 3), -100, &limit));
    limit = 130;
    var s = try rounded(a, try Q.init(-1, 3), -130, &limit);
    defer s.deinit(a);
    try std.testing.expectEqual(0, limit);
    var three = try Sum.fromInt(a, @as(i64, 3));
    defer three.deinit(a);
    var r = try s.mul(a, three);
    defer r.deinit(a);
    try r.add(a, .{ .m = 1, .exp = 0 }, false);
    try std.testing.expect(try r.small(a, 130));
    try std.testing.expect(!try r.small(a, 131));
}
