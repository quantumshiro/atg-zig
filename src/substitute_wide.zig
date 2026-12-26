//! Lemma 9.2 with common-denominator parameters, exact path counts
//! and wide dyadics. Each block borrows its rows and coefficient digits.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const Program = @import("program.zig").Program;
const batch = @import("template_batch.zig");
const wide = @import("wide.zig");
const Sum = wide.Sum;
pub const Row = @import("graded.zig").Row;

/// U, z and M are integers. b, δ and the maximum motif weight are
/// the supplied numerators divided by the same positive denominator.
pub const Parameters = struct {
    u: u64,
    level: u64,
    extra: u64,
    b: u64,
    delta: u64,
    max_fee: u64,
    denominator: u64 = 1,

    pub fn rates(p: Parameters) !Rates {
        if (p.u == 0 or p.level == 0 or p.b == 0 or p.delta == 0 or p.max_fee == 0 or p.denominator == 0) return error.InvalidParameter;
        const b: u256 = p.b;
        const d: u256 = p.denominator;
        const m = (b * p.u) / d;
        if (m < p.level) return error.InvalidPrecision;
        const mass = math.cast(i64, m) orelse return error.Overflow;
        const path_bits = math.cast(i64, (b * p.u + d - 1) / d) orelse return error.Overflow;
        const divisor = d * p.delta;
        const low = ((5 * b + d) * p.max_fee + divisor - 1) / divisor;
        const l = math.cast(i64, low) orelse return error.Overflow;
        const high = (((low + p.extra + 3) * b + 2 * d) * p.max_fee + divisor - 1) / divisor;
        const h = math.cast(i64, high) orelse return error.Overflow;
        const bottom = math.cast(i64, m + p.level + 2 * @as(u256, p.u)) orelse return error.Overflow;
        return .{ .low = l, .high = h, .level = @intCast(p.level), .bottom = -bottom, .mass = @intCast(mass), .path_bits = path_bits, .cut = @as(u128, p.u) * p.delta };
    }
};

pub const Rates = struct {
    low: i64,
    high: i64,
    level: i64,
    bottom: i64,
    mass: u64,
    path_bits: i64,
    cut: u128,
};

pub const Block = struct {
    /// Number of copies of the motif. The fee is the numerator of qᵢ.
    copies: u64,
    fee: u64,
    /// The big-endian cut bits index this table. A scalar has one row.
    rows: []const Row,
};

pub const Term = struct {
    exterior: Program,
    blocks: []const Block,
    exponent: i64,
};

pub const Limits = struct {
    /// Both exterior contractions and one visit per output and cut word.
    max_ops: u128 = 10_000_000,
    /// Peak number of dynamic programming states per cut word.
    max_states: usize = 65_536,
};

pub const Result = struct {
    retained: wide.Tensor,
    high: wide.Tensor,
    low: wide.Tensor,
    paths: wide.Tensor,
    operations: u128,
    peak_states: usize,

    pub fn deinit(r: *Result) void {
        r.retained.deinit();
        r.high.deinit();
        r.low.deinit();
        r.paths.deinit();
        r.* = undefined;
    }

    pub fn total(r: Result, a: Allocator, i: usize) !Sum {
        if (i >= r.retained.data.len) return error.IndexOutOfRange;
        var out = try r.retained.data[i].clone(a);
        errdefer out.deinit(a);
        try out.append(a, r.low.data[i], false);
        try out.append(a, r.high.data[i], false);
        return out;
    }
};

fn check(a: Allocator, t: Term, output_bits: usize, p: Parameters, r: Rates) !usize {
    var mass: u64 = 0;
    var size: usize = 1;
    for (t.blocks) |block| {
        if (block.copies == 0 or block.fee == 0 or block.fee > p.max_fee) return error.InvalidParameter;
        mass = try math.add(u64, mass, block.copies);
        if (mass > r.mass) return error.WidthExceeded;
        if (block.rows.len == 0 or !math.isPowerOfTwo(block.rows.len)) return error.NotBinary;
        size = try math.mul(usize, size, block.rows.len);
        const n: i64 = @intCast(block.copies);
        const l = try math.mul(i64, r.low, n);
        const h = try math.mul(i64, r.high, n);
        const clear = try math.mul(i64, try math.add(i64, r.low, math.cast(i64, p.extra) orelse return error.Overflow), n);
        for (block.rows) |row| {
            try row.value.z.validate();
            try row.value.high.validate();
            try row.value.low.validate();
            if (!row.value.z.divisible(-clear) or !row.value.low.divisible(-clear) or !row.value.high.divisible(h)) return error.NotDivisible;
            if (!try row.value.low.small(a, l)) return error.Inaccurate;
            var diff = try row.value.total(a);
            defer diff.deinit(a);
            if (row.one) try diff.add(a, .{ .m = 1, .exp = 0 }, true);
            if (diff.signum() != 0) return error.IncorrectIdentity;
        }
    }
    if (t.exterior.pins.len != output_bits + math.log2_int(usize, size)) return error.InvalidShape;
    return size;
}

fn addProduct(a: Allocator, dest: *Sum, x: Sum, y: Sum) !void {
    var v = try x.mul(a, y);
    defer v.deinit(a);
    try dest.append(a, v, false);
}

/// Full path-budget theorem with finite checks of its hypotheses. The
/// exterior program has output pins first, then the cut ends of the
/// selected blocks. Input rows must already realize valid templates.
pub fn evaluate(a: Allocator, output_bits: usize, terms: []const Term, p: Parameters, limits: Limits) !Result {
    const r = try p.rates();
    if (terms.len == 0) return error.EmptySet;
    if (output_bits >= @bitSizeOf(usize)) return error.Overflow;
    const count = @as(usize, 1) << @intCast(output_bits);
    if (count > limits.max_ops) return error.OperationBudgetExceeded;
    var left = limits.max_ops;
    const dims = try a.alloc(usize, output_bits);
    defer a.free(dims);
    @memset(dims, 2);
    var retained = try wide.Tensor.init(a, dims);
    errdefer retained.deinit();
    var low = try wide.Tensor.init(a, dims);
    errdefer low.deinit();
    var high = try wide.Tensor.init(a, dims);
    errdefer high.deinit();
    var paths = try wide.Tensor.init(a, dims);
    errdefer paths.deinit();
    var peak: usize = 0;
    for (terms) |term| {
        const n = try check(a, term, output_bits, p, r);
        const visits = @as(u128, count) * n;
        if (visits > left) return error.OperationBudgetExceeded;
        left -= visits;
        var signed = try term.exterior.contractWideBudget(a, false, &left);
        defer signed.deinit();
        var absolute = try term.exterior.contractWideBudget(a, true, &left);
        defer absolute.deinit();
        const factors = try a.alloc(batch.Weighted, term.blocks.len);
        defer a.free(factors);
        for (0..count) |i| {
            for (0..n) |k| {
                const pos = i * n + k;
                try paths.data[i].append(a, absolute.data[pos], false);
                if (signed.data[pos].signum() == 0) continue;
                var scale = try signed.data[pos].shifted(a, term.exponent, false);
                defer scale.deinit(a);
                var word = k;
                var active = true;
                var j = term.blocks.len;
                while (j > 0) {
                    j -= 1;
                    const block = term.blocks[j];
                    const row = block.rows[word % block.rows.len];
                    factors[j] = .{ .demand = @intFromBool(row.one), .width = @as(u128, block.copies) * block.fee, .value = row.value };
                    active = active and row.one;
                    word /= block.rows.len;
                }
                if (term.exponent < r.bottom or term.exponent >= r.level) {
                    if (active) {
                        const out = if (term.exponent < r.bottom) &low.data[i] else &high.data[i];
                        try out.append(a, scale, false);
                    }
                    continue;
                }
                var value = try batch.weighted(a, factors, r.cut, limits.max_states);
                defer value.deinit(a);
                peak = @max(peak, value.peak_states);
                try addProduct(a, &retained.data[i], scale, value.value.z);
                try addProduct(a, &low.data[i], scale, value.value.low);
                try addProduct(a, &high.data[i], scale, value.value.high);
            }
            if (!try paths.data[i].atMostPower(a, r.path_bits)) return error.PathBudgetExceeded;
        }
    }
    for (low.data, high.data) |l, h| {
        if (!h.divisible(r.level) or !try l.small(a, r.level)) return error.Inaccurate;
    }
    return .{ .retained = retained, .low = low, .high = high, .paths = paths, .operations = limits.max_ops - left, .peak_states = peak };
}

const ex = std.testing;

fn triple(a: Allocator, one: bool, l: i64, h: i64) !Row {
    var e = batch.Entry{};
    errdefer e.deinit(a);
    try e.low.add(a, .{ .m = 1, .exp = -l }, false);
    try e.high.add(a, .{ .m = 1, .exp = h }, false);
    if (one) try e.z.add(a, .{ .m = 1, .exp = 0 }, false);
    try e.z.append(a, e.low, true);
    try e.z.append(a, e.high, true);
    return .{ .one = one, .value = e };
}

const example = Parameters{ .u = 2, .b = 7, .extra = 2, .max_fee = 3, .level = 4, .delta = 1, .denominator = 3 };

fn mixed(a: Allocator) !void {
    const r = try example.rates();
    try ex.expectEqual(Rates{ .low = 38, .high = 307, .bottom = -12, .level = 4, .mass = 4, .path_bits = 5, .cut = 2 }, r);
    var d = try triple(a, true, 38, 1_000_000_000_000);
    defer d.value.deinit(a);
    const zero = Row{ .one = false, .value = .{} };
    const rows = [_]Row{ d, zero, zero, d };
    const p = Program{ .bits = 2, .pins = &.{ 0, 1 }, .gates = &.{} };
    const blocks = [_]Block{.{ .copies = 1, .fee = 3, .rows = &rows }};
    const terms = [_]Term{ .{ .exterior = p, .exponent = 0, .blocks = &blocks }, .{ .exterior = p, .exponent = -13, .blocks = &blocks }, .{ .exterior = p, .exponent = 4, .blocks = &blocks } };
    var out = try evaluate(a, 0, &terms, example, .{});
    defer out.deinit();
    var want = try Sum.fromInt(a, @as(i64, 12));
    defer want.deinit(a);
    try ex.expect(try out.paths.data[0].eql(a, want));
    var lo = try Sum.fromAtom(a, .{ .m = 1, .exp = -37 });
    defer lo.deinit(a);
    try lo.add(a, .{ .m = 1, .exp = -12 }, false);
    try ex.expect(try out.low.data[0].eql(a, lo));
    try ex.expectEqual(5, out.high.data[0].valuation().?);
    try ex.expectEqual(1_000_000_000_001, out.high.data[0].logFloor().?);
    var total = try out.total(a, 0);
    defer total.deinit(a);
    try ex.expect((try total.toDyadic()).eql(try @import("algebra.zig").Dyadic.init(34 * 4096 + 1, -12)));
    try ex.expectError(error.OperationBudgetExceeded, evaluate(a, 0, &terms, example, .{ .max_ops = out.operations - 1 }));
    try ex.expectError(error.StateLimit, evaluate(a, 0, &terms, example, .{ .max_states = 1 }));
}

test "rational motif fees, a trillion-bit high term and both sides of the exponent window" {
    try mixed(ex.allocator);
}

test "pre-cancellation path budget can exceed fixed-width integers" {
    const a = ex.allocator;
    const p = Program{ .bits = 202, .pins = &.{0}, .gates = &.{.sign(1)} };
    const terms = [_]Term{.{ .exterior = p, .exponent = 0, .blocks = &.{} }};
    var params = Parameters{ .u = 201, .b = 1, .level = 5, .extra = 0, .max_fee = 1, .delta = 1 };
    var out = try evaluate(a, 1, &terms, params, .{});
    defer out.deinit();
    for (out.retained.data, out.paths.data) |x, y| {
        try ex.expectEqual(0, x.signum());
        try ex.expectEqual(201, y.valuation().?);
    }
    params.u -= 1;
    try ex.expectError(error.PathBudgetExceeded, evaluate(a, 1, &terms, params, .{}));
}

test "zero demand and equality at the bottom of the window" {
    const a = ex.allocator;
    var v = try triple(a, false, 40, 307);
    defer v.value.deinit(a);
    const rows = [_]Row{v};
    const p = Program{ .bits = 0, .pins = &.{}, .gates = &.{} };
    var blocks = [_]Block{.{ .copies = 1, .fee = 3, .rows = &rows }};
    const terms = [_]Term{.{ .exterior = p, .exponent = -12, .blocks = &blocks }};
    var out = try evaluate(a, 0, &terms, example, .{});
    defer out.deinit();
    try ex.expectEqual(-52, out.low.data[0].valuation().?);
    try ex.expectEqual(295, out.high.data[0].valuation().?);
    try ex.expectEqual(-1, out.retained.data[0].signum());
    var total = try out.total(a, 0);
    defer total.deinit(a);
    try ex.expectEqual(0, total.signum());
    blocks[0].fee = 2;
    var include = try evaluate(a, 0, &terms, example, .{});
    defer include.deinit();
    try ex.expectEqual(0, include.retained.data[0].signum());
    blocks[0].copies = 2;
    try ex.expectError(error.NotDivisible, evaluate(a, 0, &terms, example, .{}));
    blocks[0].copies = 5;
    try ex.expectError(error.WidthExceeded, evaluate(a, 0, &terms, example, .{}));
}
