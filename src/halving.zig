//! The load induction in §10, after the affine placement and regrouping.
//! The symbolic schedule never constructs the power of two it describes.
//! The finite checker uses integer comparisons at both correction cutoffs.
const std = @import("std");
const math = std.math;
const ports = @import("poincare.zig");
const energy = @import("energy.zig");
const lanes = @import("lanes.zig");
const repack = @import("repack.zig");
const dose = @import("dose.zig");
const Affine = ports.Affine;
const Layout = energy.Layout;
const Allocator = std.mem.Allocator;
const Wide = u1024;
const testing = std.testing;

/// Given the degree exponents before and after regrouping, return
/// log₂ C for the uniform envelope in AtgCheck.Halving.Binary.structure_bound.
pub fn structural(input: u64, output: u64) u128 {
    return 18 + @as(u128, 4) * input + output;
}

fn ceilLog(n: u256) u16 {
    return if (n <= 1) 0 else @intCast(256 - @clz(n - 1));
}

/// Sufficient log₂ A for these two incidence reports, the ratio of
/// new to old bases, and an integral error coefficient per block.
/// Take an upper bound across all permitted placements when selecting
/// parameters for a family.
pub fn aggregate(c: u128, counts: dose.Report, loads: dose.Report, base_ratio: usize, coefficient: usize) !u128 {
    if (base_ratio == 0) return error.InvalidRatio;
    const k = try math.mul(u256, loads.arity, base_ratio);
    const row = try math.mul(u256, loads.multiple, k + 1);
    const block = try math.mul(u256, coefficient, @as(u256, c) + 4);
    const second = if (loads.tail_factor == 0) 0 else 1 + (ceilLog(loads.tail_factor) + 1) / 2;
    return @max(ceilLog(counts.peak_factor), (ceilLog(counts.tail_factor) + 1) / 2, ceilLog(row), second, ceilLog(block));
}

/// The parameters c,g,q bound the regrouping constant by 2^c, the
/// aggregate block constant by 2^g and the number of substeps by 2^q.
pub const Schedule = struct {
    c: u128,
    g: u128,
    q: u128,
    blocks: u256,
    loss: u256,
    spread: u256,
    high_bits: u256,
    precision: u256,

    pub fn init(c: u128, g: u128, q: u128) Schedule {
        const a: u256 = g;
        const b: u256 = c;
        const loss = 2 * a + 2 * b + 2;
        const spread = 1 + a + b;
        return .{ .c = c, .g = g, .q = q, .blocks = b + 3, .loss = loss, .spread = spread, .high_bits = 9 + 2 * a + loss + 2 * spread, .precision = 10 + 2 * a + loss + q };
    }
    pub fn validate(s: Schedule) !void {
        if (!std.meta.eql(s, init(s.c, s.g, s.q))) return error.InvalidSchedule;
    }
    /// floor(δ X) for *each* of high and low at one substitution.
    pub fn allowance(s: Schedule, reference: Reference) !u128 {
        try s.validate();
        const k = s.precision + reference.shift;
        return if (k >= 128) 0 else reference.numerator >> @intCast(k);
    }
    /// Exact sizes for an addressable instance. Does not allocate.
    pub fn finite(s: Schedule) !Factors {
        try s.validate();
        if (s.high_bits >= @bitSizeOf(usize)) return error.Overflow;
        return .{ .blocks = @intCast(s.blocks), .a = bit(s.g), .c = bit(s.c), .d = bit(s.spread), .r = bit(s.high_bits) };
    }
    fn bit(k: u256) usize {
        return @as(usize, 1) << @intCast(k);
    }
    pub fn grouping(s: Schedule, reference: u128, high: usize) !lanes.Parameters {
        const f = try s.finite();
        if (!math.isPowerOfTwo(high) or high < f.r) return error.InsufficientLanes;
        return .{ .reference = reference, .d = f.d, .r = f.r, .high = high, .tight = true };
    }
};

pub const Factors = struct {
    blocks: usize,
    a: usize,
    c: usize,
    d: usize,
    r: usize,
};

fn sumExponents(x: Affine, i: u8, y: Affine, j: u8, extra: i128) !Affine {
    if (x.shift != y.shift or !x.valid() or !y.valid()) return error.InvalidSize;
    return .{ .shift = x.shift, .coefficient = try math.add(u256, try math.mul(u256, x.coefficient, i), try math.mul(u256, y.coefficient, j)), .offset = try math.add(i128, extra, try math.add(i128, try math.mul(i128, x.offset, i), try math.mul(i128, y.offset, j))) };
}

/// For the fixed-degree family even the exponents of the powers may
/// exceed a machine word. The two supplied bounds use the same scale
/// (shift = p.levels_log) as the degree exponent of the port family.
pub const PortSchedule = struct {
    degree: Affine,
    c: Affine,
    blocks: Affine,
    loss: Affine,
    spread: Affine,
    high_bits: Affine,
    precision: Affine,
    pub fn init(p: ports.Parameters, g: Affine, q: Affine) !PortSchedule {
        const z = (try p.sizes(1)).degree;
        const degree = try sumExponents(z, 1, z, 0, 1);
        const c = try sumExponents(degree, 5, degree, 0, 18);
        const prec = try sumExponents(c, 2, g, 4, 12);
        return .{
            .degree = degree,
            .c = c,
            .blocks = try sumExponents(c, 1, c, 0, 3),
            .loss = try sumExponents(c, 2, g, 2, 2),
            .spread = try sumExponents(c, 1, g, 1, 1),
            .high_bits = try sumExponents(c, 4, g, 6, 13),
            .precision = try sumExponents(prec, 1, q, 1, 0),
        };
    }
};

/// Exact X = numerator / 2^shift. Odd reference loads retain their
/// half unit and can therefore be passed straight to the next round.
pub const Reference = struct {
    numerator: u128,
    shift: u8 = 0,
    pub fn half(x: Reference) !Reference {
        if (x.numerator % 2 == 0) return .{ .numerator = x.numerator / 2, .shift = x.shift };
        return .{ .numerator = x.numerator, .shift = try math.add(u8, x.shift, 1) };
    }
    fn scale(x: Reference) Wide {
        return @as(Wide, 1) << x.shift;
    }
};

test "calibration and rounding of both budgets" {
    const s = Schedule.init(0, 0, 2);
    try testing.expectEqual(3, s.blocks);
    try testing.expectEqual(13, s.high_bits);
    try testing.expectEqual(14, s.precision);
    try testing.expectEqual(8192, (try s.finite()).r);
    try testing.expectEqual(1, try s.allowance(.{ .numerator = 32767 }));
    try testing.expectEqual(0, try s.allowance(try (Reference{ .numerator = 32767 }).half()));
    try testing.expectError(error.InsufficientLanes, s.grouping(32768, 4096));
    const high = math.maxInt(u128);
    const big = Schedule.init(high, high, high);
    try big.validate();
    try testing.expectEqual(0, try big.allowance(.{ .numerator = high }));
    try testing.expectError(error.Overflow, big.finite());
    var forged = s;
    forged.high_bits -= 1;
    try testing.expectError(error.InvalidSchedule, forged.validate());
}
test "exponents come directly from the uniform family" {
    const p = try ports.Parameters.init(3, 4);
    const z = Affine{ .coefficient = 0, .shift = p.levels_log, .offset = 7 };
    const u = try PortSchedule.init(p, z, z);
    try testing.expectEqual(43, u.c.offset);
    try testing.expectEqual(46, u.blocks.offset);
    try testing.expectEqual(227, u.high_bits.offset);
    try testing.expectEqual(133, u.precision.offset);
    try testing.expectEqual(1, try u.high_bits.bit(7));
    try testing.expectError(error.Overflow, u.blocks.small());
    const largest = try ports.Parameters.init(math.maxInt(u64), math.maxInt(u64));
    const zero = Affine{ .coefficient = 0, .shift = largest.levels_log };
    const v = try PortSchedule.init(largest, zero, zero);
    try testing.expect(v.precision.valid());
}

/// Exact statistics of the loads of a regular layout. No selected open
/// field or previously cut field belongs in the layout's internal arcs.
pub const Moments = struct {
    positions: usize,
    bases: usize,
    total: u128,
    squares: u256,
    max_base: u128,
    peak: usize,
    energy_squared: u256,

    pub fn measure(a: Allocator, layout: Layout, m: usize) !Moments {
        var s = try layout.loads(a, m);
        defer s.deinit();
        return read(layout, s);
    }
    fn read(g: Layout, s: energy.Loads) !Moments {
        var r = Moments{ .positions = s.data.len, .bases = g.bases, .total = 0, .squares = 0, .max_base = 0, .peak = 0, .energy_squared = s.y_squared };
        for (0..g.bases) |j| {
            var row: u128 = 0;
            for (s.at(j)) |y| {
                row += y;
                r.squares += @as(u256, y) * y;
                r.peak = @max(r.peak, y);
            }
            r.max_base = @max(r.max_base, row);
            r.total += row;
        }
        if (@as(u256, s.base_load) * r.positions + 2 * @as(u256, s.width) != r.total or
            @as(Wide, s.width) * s.width > s.y_squared) return error.InvalidLoad;
        return r;
    }

    /// Smallest integral upper bound on max(M₁,M₂) * n, using only
    /// the squared second moment. Used to choose the initial reference.
    pub fn required(self: Moments) !u256 {
        const n: Wide = self.positions;
        const q = n * self.squares;
        const sq = math.sqrt(q);
        const ceil = @as(Wide, sq) + @intFromBool(@as(Wide, sq) * sq != q);
        return math.cast(u256, @max(ceil, @as(Wide, self.max_base) * self.bases)) orelse error.Overflow;
    }

    /// Exact test of (10.5). Multiplication by n cancels both means.
    pub fn check(r: Moments, reference: Reference, d: usize) !void {
        if (d == 0 or r.positions == 0 or r.bases == 0 or r.positions % r.bases != 0) return error.InvalidShape;
        if (@as(Wide, r.total) * reference.scale() > reference.numerator) return error.Total;
        try r.moments(reference, d);
    }

    fn moments(r: Moments, x: Reference, multiple: usize) !void {
        const lim = @as(Wide, multiple) * x.numerator;
        const den = x.scale();
        if (@as(Wide, r.max_base) * r.bases * den > lim) return error.FirstMoment;
        if (@as(Wide, r.positions) * r.squares * den * den > lim * lim) return error.SecondMoment;
    }
};

pub const Occurrence = struct { high: usize = 0, low: usize = 0 };
pub const Substep = struct {
    occurrences: []const Occurrence,
};
pub const Block = struct {
    after: Layout,
    substitutions: []const Substep,
};
pub const Round = struct {
    before: Layout,
    regrouped: Layout,
    blocks: []const Block,
    m: usize,
};

pub const Receipt = struct {
    before: Moments,
    regrouped: Moments,
    after: Moments,
    next: Reference,
    steps: usize,
    occurrences: usize,
    total_high: u128,
    total_low: u128,
    correction_squares: u256,
    scaled_tail: ?Wide,
};

fn square(x: Wide) Wide {
    return x * x;
}

fn regroup(a: Allocator, g: Layout, m: usize, old: Moments, x: Reference, p: Factors) !Moments {
    var loads = try g.loads(a, m);
    defer loads.deinit();
    const u = try Moments.read(g, loads);
    const n: Wide = old.positions;
    const k: Wide = u.positions;
    const den = x.scale();
    const cap = @as(Wide, p.c) * x.numerator;
    if (k * p.r < n or k * p.r > p.c * n) return error.GroupCount;
    if (@as(Wide, u.peak) > 2 * @as(Wide, p.r) * old.peak) return error.Peak;
    if (@as(Wide, u.energy_squared) * den * den > square(cap)) return error.WidthEnergy;
    try u.moments(x, p.c);
    var t: Wide = 0;
    for (loads.data) |y| t += square(n * den * y -| cap * p.r);
    if (t > p.c * n * square(@as(Wide, p.d) * x.numerator)) return error.Excess;
    return u;
}

/// Check the numerical interface to one round. Reconstruct the energy
/// from every layout, combine corrections per occurrence, and test
/// each of the two cutoffs before squaring the combined counts.
/// The block coefficient is at most A/(r+1). Tensor identities and
/// the actual repacking paths are verified by the individual stages.
pub fn audit(a: Allocator, s: Schedule, x: Reference, t: Round) !Receipt {
    const p = try s.finite();
    if (t.blocks.len != p.blocks) return error.BlockCount;
    const old = try Moments.measure(a, t.before, t.m);
    try old.check(x, p.d);
    const bar = try regroup(a, t.regrouped, t.m, old, x, p);
    const den = x.scale();
    const n: Wide = old.positions;
    const k: Wide = bar.positions;
    const rule = Rule{ .numerator = p.a, .denominator = p.blocks + 1, .precision = s.precision, .substeps_log = s.q };
    const threshold = @as(Wide, p.a) * p.c * p.r * x.numerator;
    const r = try runBlocks(a, rule, x, t, old, bar, threshold);
    const dx = @as(Wide, p.d) * x.numerator;
    if (r.scaled_tail.? > square(p.a) * p.c * n * square(dx)) return error.CorrectionTail;
    const total = @as(Wide, r.total_high) + r.total_low;
    const b = 4 * square(p.a) * square(p.c);
    if (k * r.correction_squares * p.r * den * den > b * (@as(Wide, p.r) * x.numerator * den * total + square(dx))) return error.CorrectionSquares;
    try r.after.check(r.next, p.d);
    return r;
}

/// Per-block error coefficient numerator/denominator, and the two
/// per-substitution limits, each floor(X * 2^-precision).
pub const Rule = struct {
    numerator: usize,
    denominator: usize,
    precision: u256,
    substeps_log: u128,
    pub fn allowance(rule: Rule, x: Reference) u128 {
        if (rule.precision >= 128) return 0;
        const bits = rule.precision + x.shift;
        return if (bits >= 128) 0 else x.numerator >> @intCast(bits);
    }
};
fn runBlocks(a: Allocator, rule: Rule, x: Reference, t: Round, old: Moments, bar: Moments, threshold: ?Wide) !Receipt {
    if (rule.denominator == 0) return error.ZeroDenominator;
    const n: Wide = old.positions;
    const k: Wide = bar.positions;
    const den = x.scale();
    const cap = rule.allowance(x);
    const weight = square(rule.denominator);
    var r = Receipt{ .before = old, .regrouped = bar, .after = bar, .next = try x.half(), .steps = 0, .occurrences = 0, .total_high = 0, .total_low = 0, .correction_squares = 0, .scaled_tail = if (threshold != null) 0 else null };
    for (t.blocks) |block| {
        r.steps = try math.add(usize, r.steps, block.substitutions.len);
        if (ceilLog(r.steps) > rule.substeps_log) return error.SubstepCount;
        var v: u256 = 0;
        for (block.substitutions) |sub| {
            r.occurrences = try math.add(usize, r.occurrences, sub.occurrences.len);
            var high: u128 = 0;
            var low: u128 = 0;
            for (sub.occurrences) |o| {
                high += o.high;
                low += o.low;
                const f = @as(u256, o.high) + o.low;
                v += f * f;
                if (threshold) |limit| r.scaled_tail.? += square(n * den * f -| limit);
            }
            if (high > cap) return error.HighCutoff;
            if (low > cap) return error.LowCutoff;
            r.total_high += high;
            r.total_low += low;
        }
        r.correction_squares += v;
        const w = try Moments.measure(a, block.after, t.m);
        if (w.positions > r.after.positions) return error.PositionCount;
        const error_term = square(rule.numerator) * (square(k * t.m) + k * v);
        if (4 * weight * w.energy_squared > weight * r.after.energy_squared + 4 * error_term) return error.BlockEnergy;
        r.after = w;
    }
    return r;
}

fn divideByFourPower(x: Wide, r: usize) Wide {
    if (r >= 512) return @intFromBool(x != 0);
    const bits: u10 = @intCast(2 * r);
    const value = x >> bits;
    return value + @as(Wide, @intFromBool((value << bits) != x));
}

/// Test the observed sufficient bound of Halving.measured. This route
/// uses the measured energy after regrouping and the actual sum of f².
/// The prescribed spread d and both moment bounds are checked on input
/// and output. No lower bound on the number of high bits is needed here.
pub fn measured(a: Allocator, rule: Rule, x: Reference, d: usize, t: Round) !Receipt {
    const old = try Moments.measure(a, t.before, t.m);
    try old.check(x, d);
    const bar = try Moments.measure(a, t.regrouped, t.m);
    if (bar.positions > old.positions) return error.PositionCount;
    const r = try runBlocks(a, rule, x, t, old, bar, null);
    const den = x.scale();
    const base = 2 * den * r.after.positions * t.m;
    if (base > x.numerator) return error.Overhead;
    const k: Wide = bar.positions;
    const b = square(rule.denominator);
    const cost = @as(Wide, t.blocks.len) * square(k * t.m) + k * r.correction_squares;
    const initial = divideByFourPower(16 * square(den) * b * bar.energy_squared, t.blocks.len);
    const errors = 16 * square(den) * square(rule.numerator) * cost;
    if (initial + errors > b * square(x.numerator - base)) return error.InsufficientDecay;
    try r.after.check(r.next, d);
    return r;
}

/// Attach the field routing verification to an integral-reference
/// round. The layout is taken directly from the validated plan.
pub fn replay(a: Allocator, s: Schedule, reference: u128, high: usize, before: Layout, m: usize, choice: lanes.Plan, plan: repack.Plan, options: repack.Options, blocks: []const Block) !Receipt {
    const grouping = try s.grouping(reference, high);
    _ = try repack.verify(a, plan, before, m, grouping, choice, options);
    return audit(a, s, .{ .numerator = reference }, .{ .before = before, .regrouped = plan.layout, .m = m, .blocks = blocks });
}

const Pair = struct {
    arcs: [2]energy.Arc,
    fn init(items: []const usize) Pair {
        return .{ .arcs = .{ .{ .from = 0, .to = 1, .shift = 0, .widths = items }, .{ .from = 1, .to = 0, .shift = 0, .widths = items } } };
    }
    fn layout(p: *const Pair) Layout {
        return .{ .lanes = p.arcs[0].widths.len, .bases = 2, .arcs = &p.arcs };
    }
};

test "one calibrated round, three blocks, and both precisions" {
    const a = testing.allocator;
    const s = Schedule.init(0, 0, 2);
    const x = Reference{ .numerator = 65537 };
    const old = Pair.init(&([_]usize{1} ** 8192));
    const regrouped = Pair.init(&.{8192});
    const h = Pair.init(&.{4096});
    const f = Pair.init(&.{2048});
    const final = Pair.init(&.{1024});
    var counts = [_]Occurrence{ .{ .high = 3, .low = 1 }, .{ .high = 1, .low = 3 } };
    const steps = [_]Substep{.{ .occurrences = &counts }};
    var blocks = [_]Block{ .{ .after = h.layout(), .substitutions = &steps }, .{ .after = f.layout(), .substitutions = &steps }, .{ .after = final.layout(), .substitutions = &steps } };
    const round = Round{ .before = old.layout(), .regrouped = regrouped.layout(), .blocks = &blocks, .m = 1 };
    const res = try audit(a, s, x, round);
    try testing.expectEqual(3, res.steps);
    try testing.expectEqual(12, res.total_high);
    try testing.expectEqual(12, res.total_low);
    try testing.expectEqual(96, res.correction_squares);
    try testing.expectEqual(0, res.scaled_tail.?);
    try testing.expectEqual(49152, try res.before.required());
    try testing.expectEqual(4098, res.after.total);
    try testing.expectEqual(65537, res.next.numerator);
    try testing.expectEqual(1, res.next.shift);
    counts[0].high = 4;
    try testing.expectError(error.HighCutoff, audit(a, s, x, round));
    counts[0] = .{ .high = 3, .low = 2 };
    try testing.expectError(error.LowCutoff, audit(a, s, x, round));
    counts[0].low = 1;
    try testing.expectError(error.SubstepCount, audit(a, Schedule.init(0, 0, 1), x, round));
    blocks[2].after = f.layout();
    try testing.expectError(error.BlockEnergy, audit(a, s, x, round));
}

test "round moments can fail separately and require integer ceilings" {
    const old = Pair.init(&.{ 0, 1 });
    const u = try Moments.measure(testing.allocator, old.layout(), 1);
    try testing.expectEqual(9, try u.required());
    try testing.expectError(error.SecondMoment, u.check(.{ .numerator = 8 }, 1));
    try u.check(.{ .numerator = 9 }, 1);
    var skew = u;
    skew.max_base = 5;
    try testing.expectError(error.FirstMoment, skew.check(.{ .numerator = 9 }, 1));
}

test "derive the aggregate exponent from measured incidence constants" {
    const a = testing.allocator;
    var p = try dose.Lists.init(a, .{ .input_bases = 1, .input_lanes = 4, .output_bases = 1, .output_lanes = 2, .arity = 2 }, &.{ .{ .origin = 0 }, .{ .origin = 2 } });
    defer p.deinit();
    const r = try dose.inspect(a, p, &.{ 1, 9, 2, 3 }, &.{ 7, 1 }, 1, 3);
    try testing.expectEqual(5, try aggregate(7, r, r, 1, 2));
    try testing.expectEqual(29, structural(2, 3));
    try testing.expectError(error.InvalidRatio, aggregate(7, r, r, 0, 2));
}

/// Search the legal dyadic grouping sizes, then the nonempty block
/// prefixes in order. The returned choice owns both plans. Blocks are
/// supplied by the caller and still need their tensor substitution checks.
pub const Search = struct {
    reference: u128,
    high: usize,
    m: usize,
    rule: Rule,
    before: Layout,
    blocks: []const Block,
    options: repack.Options = .{},

    pub const Found = struct {
        parameters: lanes.Parameters,
        choice: lanes.Plan,
        plan: repack.Plan,
        used: usize,
        receipt: Receipt,

        pub fn deinit(self: *Found) void {
            self.choice.deinit();
            self.plan.deinit();
            self.* = undefined;
        }

        pub fn verify(f: Found, a: Allocator, t: Search) !void {
            const p = f.parameters;
            if (p.reference != t.reference or p.high != t.high or !p.tight or
                f.used == 0 or f.used > t.blocks.len) return error.InvalidSchedule;
            _ = try repack.verify(a, f.plan, t.before, t.m, p, f.choice, t.options);
            const got = try measured(a, t.rule, .{ .numerator = t.reference }, p.d, .{ .before = t.before, .regrouped = f.plan.layout, .m = t.m, .blocks = t.blocks[0..f.used] });
            if (!std.meta.eql(got, f.receipt)) return error.InvalidReceipt;
        }
    };

    pub fn find(t: Search, a: Allocator) !Found {
        if (t.high < 2 or !math.isPowerOfTwo(t.high) or t.before.lanes < t.high or t.reference == 0 or
            t.blocks.len == 0 or t.rule.denominator == 0) return error.InvalidParameter;
        const x = Reference{ .numerator = t.reference };
        const initial = try Moments.measure(a, t.before, t.m);
        try initial.check(x, math.sqrt(t.high));
        var r: usize = 2;
        while (true) {
            const d: usize = math.sqrt(r);
            if (try initial.required() <= @as(u256, d) * t.reference) {
                if (try t.at(a, .{ .high = t.high, .r = r, .d = d, .reference = t.reference, .tight = true })) |result| return result;
            }
            if (r == t.high) break;
            r *= 2;
        }
        return error.NoHalving;
    }

    fn at(t: Search, a: Allocator, p: lanes.Parameters) !?Found {
        var choice = lanes.choose(a, t.before, t.m, p) catch |e| switch (e) {
            error.NoTransform => return null,
            else => return e,
        };
        var keep = false;
        defer if (!keep) choice.deinit();
        var plan = try repack.compile(a, t.before, t.m, p, choice, t.options);
        defer if (!keep) plan.deinit();
        _ = try repack.verify(a, plan, t.before, t.m, p, choice, t.options);
        for (0..t.blocks.len) |i| {
            const receipt = measured(a, t.rule, .{ .numerator = t.reference }, p.d, .{ .before = t.before, .regrouped = plan.layout, .m = t.m, .blocks = t.blocks[0 .. i + 1] }) catch |e| switch (e) {
                error.InsufficientDecay, error.Overhead, error.Total, error.FirstMoment, error.SecondMoment => continue,
                error.BlockEnergy, error.PositionCount, error.SubstepCount, error.HighCutoff, error.LowCutoff => return null,
                else => return e,
            };
            keep = true;
            return .{ .parameters = p, .choice = choice, .plan = plan, .used = i + 1, .receipt = receipt };
        }
        return null;
    }
};

test "a finite search inspects the actual paths and accepts the second prefix" {
    const a = testing.allocator;
    const old = Pair.init(&.{ 1, 1, 1, 1, 1, 1, 1, 1 });
    const first = Pair.init(&.{8});
    const last = Pair.init(&.{4});
    const sub = [_]Substep{.{ .occurrences = &.{.{ .high = 1, .low = 1 }} }};
    const blocks = [_]Block{ .{ .after = first.layout(), .substitutions = &sub }, .{ .after = last.layout(), .substitutions = &sub } };
    var request = Search{ .reference = 64, .high = 8, .m = 1, .rule = .{ .numerator = 1, .denominator = 4, .precision = 5, .substeps_log = 1 }, .before = old.layout(), .blocks = &blocks };
    var result = try request.find(a);
    defer result.deinit();
    try result.verify(a, request);
    try testing.expectEqual(2, result.used);
    try testing.expectEqual(4, result.parameters.r);
    try testing.expectEqual(3072, result.receipt.regrouped.energy_squared);
    try testing.expectEqual(18, result.receipt.after.total);
    try testing.expectEqual(8, result.receipt.correction_squares);
    try testing.expectEqual(32, result.receipt.next.numerator);
    result.receipt.total_high += 1;
    try testing.expectError(error.InvalidReceipt, result.verify(a, request));
    request.blocks = blocks[0..1];
    try testing.expectError(error.NoHalving, request.find(a));
    try testing.expectEqual(1, divideByFourPower(1, 512));
    try testing.expectEqual(0, divideByFourPower(0, math.maxInt(usize)));
    try testing.expectEqual(2, divideByFourPower(5, 1));
}
fn writeWidths(w: *std.Io.Writer, g: Layout) !void {
    try w.writeByte('[');
    var sep = false;
    for (g.arcs) |arc| for (arc.widths) |value| {
        if (sep) try w.writeByte(',');
        try w.print("{d}", .{value});
        sep = true;
    };
    try w.writeByte(']');
}

/// Emit an AtgCheck.Halving.Trace expression, suitable for `decide +kernel`.
/// Check the two fields trace.record.valid and trace.limits before
/// invoking AtgCheck.Halving.Trace.checked. Each outgoing width occurs once.
pub fn writeLean(a: Allocator, w: *std.Io.Writer, rule: Rule, x: Reference, d: usize, t: Round) !void {
    const r = try measured(a, rule, x, d, t);
    try w.print("⟨{d},{d},{d},{d},{d},{d},{d},{d},{d},", .{ rule.numerator, rule.denominator, t.m, r.regrouped.positions, r.after.positions, x.numerator, x.scale(), rule.precision, rule.substeps_log });
    try writeWidths(w, t.regrouped);
    try w.writeAll(",[");
    for (t.blocks, 0..) |block, i| {
        if (i != 0) try w.writeByte(',');
        try w.writeByte('(');
        try writeWidths(w, block.after);
        try w.writeAll(",[");
        for (block.substitutions, 0..) |batch, j| {
            if (j != 0) try w.writeByte(',');
            try w.writeByte('[');
            for (batch.occurrences, 0..) |o, k| {
                if (k != 0) try w.writeByte(',');
                try w.print("({d},{d})", .{ o.high, o.low });
            }
            try w.writeByte(']');
        }
        try w.writeAll("])");
    }
    try w.writeAll("]⟩");
}
