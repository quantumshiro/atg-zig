//! Exact size and scheduling checks for the powers-of-two case of
//! Lemma 17.1. A bit length b stands for dimension 2^b. The program
//! never allocates a matrix or raises 2 to a dimension-sized power.
//! Multiplicities count repeated factors or repeated output steps.
//! Actual read entries and norm bounds remain premises of the lemma.
const std = @import("std");
const math = std.math;
const Phase = @import("circuit.zig").Phase;

pub const Ratio = struct {
    num: u64,
    den: u64,

    fn under(r: Ratio, x: u128, y: u128) bool {
        return @as(u256, x) * r.den <= @as(u256, y) * r.num;
    }
};

pub const Scalar = struct { bits: u128, count: u128 = 1 };

pub const Output = struct {
    phase: Phase,
    copy_aux: usize,
    count: u128 = 1,
    /// The correction has rank at most 2^rank_bits. Null means rank zero.
    /// To check a whole polynomial family use the inner dimension of UV.
    rank_bits: ?u128 = null,
};

pub const Parameters = struct {
    /// J = 2^log_j and s = 2^log_s. In particular ε = log_s/log_j.
    log_j: u16,
    log_s: u16,
    /// M in the bound n_F ≤ M n_D. Only used with two phases.
    m: Ratio = .{ .num = 1, .den = 1 },
    /// Set to the shortfall fraction c for the separate B-only case.
    only_b: ?Ratio = null,
};

pub const Format = struct {
    c_bits: u128,
    d_bits: u128,
    e: []const Scalar = &.{},
    f: []const Scalar = &.{},
    slot_bits: u128 = 0,
    aux_bits: []const u128,
    shared_bits: u128 = 0,
    outputs: []const Output,
};

/// A digit split in logs. U = 2^u, H = 2^h, V = 2^(h+w).
pub const Digits = struct {
    u: u128,
    h: u128,
    w: u128,

    pub fn valid(d: Digits, bits: u128, log_j: u16, lambda: u64) bool {
        const v = @as(u256, d.h) + d.w;
        const route = @as(u256, d.u) + d.h;
        return d.u + v == bits and
            (v == 0 or (d.u >= v + lambda and d.h >= lambda)) and
            bits <= 2 * route and 2 * route <= @as(u256, bits) + 4 * @as(u256, log_j) + 3 * @as(u256, lambda);
    }
};

/// P=J bounds every prime divisor of these power-of-two orders. Λ=J^(a+5+3005e) pays for
/// the union of all bad columns. The exponents a,e are rounded up.
pub const Powers = struct {
    a: u32,
    e: u32,
    q: u64,
    lambda: u64,
    log_j: u16,

    pub fn init(j: u16, s: u16, followers: u128) !Powers {
        if (j < 2 or s < 2) return error.InvalidScale;
        const labels = try math.add(u128, followers, 2);
        const log_count = math.log2_int_ceil(u128, labels);
        const a = try math.divCeil(u32, log_count, j);
        const e = try math.divCeil(u32, s, j);
        const q = @as(u64, a) + 5 + 3005 * @as(u64, e);
        return .{ .a = a, .e = e, .q = q, .lambda = q * j, .log_j = j };
    }

    /// Specialization of the prime-factor stopping rule in (17.7).
    /// Small groups use V=H=1. The proof allows a discrepancy on
    /// these labels too, even if all of their bits take the detour.
    pub fn split(p: Powers, bits: u128) Digits {
        const l: u128 = p.lambda;
        if (bits <= 2 * @as(u128, p.log_j) + 3 * l) return .{ .u = bits, .h = 0, .w = 0 };
        const u: u128 = @intCast((@as(u256, bits) + l + 1) / 2);
        return .{ .u = u, .h = l, .w = bits - u - l };
    }
};

const Group = struct {
    bits: u128 = 0,
    count: u128 = 0,

    fn measure(labels: []const Scalar) !Group {
        var g = Group{};
        for (labels) |label| {
            if (label.count == 0) return error.EmptyRun;
            g.count = try math.add(u128, g.count, label.count);
            g.bits = try math.add(u128, g.bits, try math.mul(u128, label.count, label.bits));
        }
        return g;
    }

    /// The sum is bounded by the prevalidated total bit length.
    fn routed(labels: []const Scalar, p: Powers) u128 {
        var sum: u128 = 0;
        for (labels) |label| {
            const d = p.split(label.bits);
            sum += (label.bits - d.w) * label.count;
        }
        return sum;
    }
};

pub const Load = struct {
    c: u128,
    d: u128,
    e: u128,
    f: u128,
    aux: u128,

    pub fn total(b: Load) !u128 {
        return math.cast(u128, @as(u256, b.c) + b.d + b.e + b.f + b.aux) orelse error.Overflow;
    }
};

pub const Checks = struct {
    size: bool,
    scale: bool,
    controller: bool,
    auxiliary: bool,
    followers: bool,
    endpoint: bool,
    outputs: bool,
    early_payload: bool,
    total_payload: bool,
    rank: bool,
    split: bool,

    pub fn all(checks: Checks) bool {
        inline for (std.meta.fields(Checks)) |item| if (!@field(checks, item.name)) return false;
        return true;
    }
};

/// Exponents k of 2^-k. The height squared is 2^-height/N.
/// Every output date is the cluster start plus i·2^-spacing, i≥1.
/// Each read precedes its output by 2^-advance.
pub const Exponents = struct {
    spacing: u32,
    advance: u32,
    slab: u32,
    height: u32,
    gain: u32,
    tax: u32,
    correction: u32,
    combined: u32,

    fn from(s: u32) Exponents {
        return .{
            .spacing = 9 * s,
            .advance = 10 * s,
            .slab = 11 * s,
            .height = 50 * s,
            .gain = 52 * s,
            .tax = 311 * s - 2,
            .correction = 3000 * s,
            .combined = 2000 * s,
        };
    }
};

pub const Event = union(enum) {
    read_a: u128,
    reset_f,
    reset_e,
    read_b: u128,
};

pub const Report = struct {
    memory: Load,
    detour: Load,
    followers: u128,
    count_a: u128,
    count_b: u128,
    stages: u256,
    payload_a: u128,
    payload_b: u128,
    peak_rank_bits: ?u128,
    powers: Powers,
    exponents: Exponents,
    /// The chosen positive δ at R. Null for phase B alone.
    delta: ?Ratio,
    shortfall: Ratio,
    /// Fraction for both the large-s check and the half-split error.
    fraction: Ratio,
    /// Twice the actual discrepancy and twice the analytic upper bound.
    discrepancy_twice: u256,
    loss_twice: u256,
    degree: u256,
    /// Upper bound on log₂(1 + coefficient ℓ¹ mass).
    log_mass: u512,
    checks: Checks,

    /// k is zero based, read ordinals are one based. Empty clusters
    /// still contribute their respective resets in the general case.
    pub fn event(r: Report, k: u256) !Event {
        if (k >= r.stages) return error.InvalidIndex;
        if (k < r.count_a) return .{ .read_a = @intCast(k + 1) };
        var offset = k - r.count_a;
        if (r.delta != null) {
            if (offset == 0) return .reset_f;
            if (offset == 1) return .reset_e;
            offset -= 2;
        }
        if (offset >= r.count_b) return error.InvalidIndex;
        return .{ .read_b = @intCast(offset + 1) };
    }

    pub fn verify(r: Report, params: Parameters, data: Format) !void {
        const rebuilt = try inspect(params, data);
        if (!std.meta.eql(r, rebuilt)) return error.InvalidReport;
        if (!r.checks.all()) return error.UnmetBound;
    }
};

/// x ≤ y·2^k without materializing the product or shifting by
/// the width of a machine integer.
fn fits(x: u128, y: u128, k: u32) bool {
    if (x == 0) return true;
    if (k >= 128) return y != 0;
    return ((x - 1) >> @intCast(k)) < y;
}

/// x·2^k ≤ y.
fn scaled(x: u128, k: u32, y: u128) bool {
    if (k >= 128) return x == 0;
    return x <= (y >> @intCast(k));
}

pub fn inspect(params: Parameters, data: Format) !Report {
    const e = try Group.measure(data.e);
    const f = try Group.measure(data.f);
    const followers = try math.add(u128, e.count, f.count);
    const p = try Powers.init(params.log_j, params.log_s, followers);
    const single = params.only_b != null;
    var delta: ?Ratio = null;
    var fraction: Ratio = undefined;
    var shortfall: Ratio = undefined;
    if (params.only_b) |c| {
        if (c.num == 0 or c.num >= c.den) return error.InvalidFraction;
        if (followers != 0) return error.UnexpectedFollower;
        shortfall = c;
        fraction = .{ .num = c.den - c.num, .den = try math.mul(u64, 200, c.den) };
    } else {
        const m = params.m;
        if (m.den == 0 or m.num < m.den) return error.InvalidRatio;
        delta = .{ .num = m.den, .den = try math.mul(u64, 100, m.num) };
        fraction = .{ .num = m.den, .den = try math.mul(u64, 10_000, m.num) };
        shortfall = fraction;
    }

    var aux = data.slot_bits;
    for (data.aux_bits) |k| aux = try math.add(u128, aux, k);
    const memory = Load{ .c = data.c_bits, .d = data.d_bits, .e = e.bits, .f = f.bits, .aux = aux };
    const n = try memory.total();
    const detour = Load{
        .c = data.c_bits - p.split(data.c_bits).w,
        .d = if (single) 0 else data.d_bits - p.split(data.d_bits).w,
        .e = Group.routed(data.e, p),
        .f = Group.routed(data.f, p),
        .aux = aux,
    };
    var counts = [2]u128{ 0, 0 };
    var payload = [2]u128{ 0, 0 };
    var peak: ?u128 = null;
    for (data.outputs) |o| {
        if (o.count == 0) return error.EmptyRun;
        if (o.phase == .A and (single or counts[1] != 0)) return error.InvalidPhase;
        if (o.copy_aux >= data.aux_bits.len or data.aux_bits[o.copy_aux] == 0) return error.InvalidProjection;
        const k: usize = if (o.phase == .A) 0 else 1;
        counts[k] = try math.add(u128, counts[k], o.count);
        payload[k] = try math.add(u128, payload[k], try math.mul(u128, o.count, data.aux_bits[o.copy_aux]));
        if (o.rank_bits) |rb| peak = @max(peak orelse 0, rb);
    }
    const count = try math.add(u128, counts[0], counts[1]);
    const paid = try math.add(u128, payload[0], payload[1]);
    const endpoint = try math.add(u128, paid, data.shared_bits);
    const degree = 2 * (@as(u256, count) + 1);
    const exponents = Exponents.from(params.log_s);
    const discrepancy = if (single) 2 * @as(u256, detour.c) - memory.c else 2 * @as(u256, (try detour.total()) - aux) - (n - aux);
    const loss = (@as(u256, followers) + 2) * (4 * @as(u256, params.log_j) + 3 * @as(u256, p.lambda));
    std.debug.assert(discrepancy <= loss);
    return .{
        .memory = memory,
        .detour = detour,
        .followers = followers,
        .count_a = counts[0],
        .count_b = counts[1],
        .stages = @as(u256, count) + @as(u2, if (single) 0 else 2),
        .payload_a = payload[0],
        .payload_b = payload[1],
        .peak_rank_bits = peak,
        .powers = p,
        .exponents = exponents,
        .delta = delta,
        .shortfall = shortfall,
        .fraction = fraction,
        .discrepancy_twice = discrepancy,
        .loss_twice = loss,
        .degree = degree,
        .log_mass = @as(u512, degree) * (@as(u512, n) + 1),
        .checks = .{
            .size = n >= 1,
            .scale = fits(fraction.den, fraction.num, params.log_s),
            .controller = fits(n, data.d_bits, params.log_s),
            .auxiliary = scaled(aux, 2 * @as(u32, params.log_s), n),
            .followers = single or params.m.under(f.bits, data.d_bits),
            // N, payload and endpoint bits are integers. A positive
            // difference cannot be as small as s^-60.
            .endpoint = endpoint == n,
            .outputs = fits(count, 1, 5 * @as(u32, params.log_s)),
            .early_payload = single or shortfall.under(e.bits + f.bits -| payload[0], data.d_bits),
            .total_payload = shortfall.under(n -| paid, data.d_bits),
            .rank = if (peak) |k| @as(u256, k) + exponents.correction <= n else true,
            .split = loss * fraction.den <= 2 * @as(u256, data.d_bits) * fraction.num,
        },
    };
}
test "compressed symbolic schedule passes without materializing rank powers or output lists" {
    const t = std.testing;
    const n = 1 << 100;
    const aux = 1 << 40;
    const count = 1 << 59;
    const params = Parameters{ .log_j = 30, .log_s = 30 };
    const shape = Format{
        .c_bits = n / 4 - aux,
        .d_bits = n / 2,
        .e = &.{.{ .bits = n / 8 }},
        .f = &.{.{ .bits = n / 16, .count = 2 }},
        .aux_bits = &.{aux},
        .outputs = &.{
            .{ .phase = .A, .copy_aux = 0, .count = count, .rank_bits = n - 90_000 },
            .{ .phase = .B, .copy_aux = 0, .count = count },
        },
    };
    const r = try inspect(params, shape);
    try r.verify(params, shape);
    try t.expect(r.checks.all());
    try t.expectEqual(n, try r.memory.total());
    try t.expectEqual(3, r.followers);
    try t.expectEqual(3011, r.powers.q);
    try t.expectEqual(90_330, r.powers.lambda);
    try t.expectEqual(270, r.exponents.spacing);
    try t.expectEqual(330, r.exponents.slab);
    try t.expectEqual(1560, r.exponents.gain);
    try t.expectEqual(9328, r.exponents.tax);
    try t.expectEqual(2 * count + 2, r.stages);
    try t.expectEqual(4 * count + 2, r.degree);
    try t.expectEqual((4 * count + 2) * (n + 1), r.log_mass);
    try t.expectEqual(1, (try r.event(0)).read_a);
    try t.expectEqual(count, (try r.event(count - 1)).read_a);
    try t.expect((try r.event(count)) == .reset_f);
    try t.expect((try r.event(count + 1)) == .reset_e);
    try t.expectEqual(1, (try r.event(count + 2)).read_b);
    try t.expectEqual(count, (try r.event(r.stages - 1)).read_b);
    try t.expectError(error.InvalidIndex, r.event(r.stages));
    var forged = r;
    forged.exponents.correction -= 1;
    try t.expectError(error.InvalidReport, forged.verify(params, shape));
    forged = r;
    forged.detour.c -= 1;
    try t.expectError(error.InvalidReport, forged.verify(params, shape));
    var outputs = shape.outputs[0..2].*;
    outputs[0].rank_bits = n - 89_999;
    var mutant = shape;
    mutant.outputs = &outputs;
    const bad = try inspect(params, mutant);
    try t.expect(!bad.checks.rank);
    try t.expectError(error.UnmetBound, bad.verify(params, mutant));
}

test "single B phase, no followers, arbitrary c, and boundary checks" {
    const t = std.testing;
    const params = Parameters{ .log_j = 32, .log_s = 16, .only_b = .{ .num = 3, .den = 7 } };
    const n = 1 << 80;
    const aux = 1 << 48;
    const count = 1 << 32;
    const shape = Format{
        .c_bits = n / 2 - aux,
        .d_bits = n / 2,
        .aux_bits = &.{aux},
        .outputs = &.{.{ .phase = .B, .copy_aux = 0, .count = count }},
    };
    const r = try inspect(params, shape);
    try r.verify(params, shape);
    try t.expectEqual(0, r.detour.d);
    try t.expectEqual(count, r.stages);
    try t.expect(r.delta == null);
    try t.expectEqual(4, r.fraction.num);
    try t.expectEqual(1400, r.fraction.den);
    try t.expectEqual(count, (try r.event(count - 1)).read_b);
    var mutant = shape;
    mutant.e = &.{.{ .bits = 0 }};
    try t.expectError(error.UnexpectedFollower, inspect(params, mutant));
    mutant = shape;
    mutant.outputs = &.{.{ .phase = .A, .copy_aux = 0, .count = count }};
    try t.expectError(error.InvalidPhase, inspect(params, mutant));
    mutant = shape;
    mutant.shared_bits = 1;
    try t.expect(!(try inspect(params, mutant)).checks.endpoint);
    mutant = shape;
    mutant.slot_bits = 1;
    mutant.c_bits -= 1;
    try t.expect(!(try inspect(params, mutant)).checks.auxiliary);
    mutant = shape;
    mutant.outputs = &.{.{ .phase = .B, .copy_aux = 1, .count = count }};
    try t.expectError(error.InvalidProjection, inspect(params, mutant));
    mutant = shape;
    mutant.outputs = &.{.{ .phase = .B, .copy_aux = 0, .count = 0 }};
    try t.expectError(error.EmptyRun, inspect(params, mutant));
    mutant = shape;
    mutant.c_bits = math.maxInt(u128);
    try t.expectError(error.Overflow, inspect(params, mutant));
    var weak = params;
    weak.only_b = .{ .num = 1, .den = 1 };
    try t.expectError(error.InvalidFraction, inspect(weak, shape));
}

test "digit stopping rule and wide comparisons at exact thresholds" {
    const t = std.testing;
    for ([_]u16{ 2, 3, 17, math.maxInt(u16) }) |j| {
        const p = try Powers.init(j, 63, math.maxInt(u128) - 2);
        const cutoff = 2 * @as(u128, j) + 3 * @as(u128, p.lambda);
        for ([_]u128{ 0, 1, cutoff - 1, cutoff, cutoff + 1, cutoff + 2, math.maxInt(u128) }) |bits| {
            const d = p.split(bits);
            try t.expect(d.valid(bits, j, p.lambda));
            if (bits <= cutoff) try t.expect(d.u == bits and d.h == 0 and d.w == 0);
            if (bits > cutoff) try t.expect(d.u >= d.h + d.w + p.lambda and d.h == p.lambda);
            var broken = d;
            broken.h += 1;
            try t.expect(!broken.valid(bits, j, p.lambda));
        }
    }
    const max = math.maxInt(u128);
    try t.expect(fits(max, 1, 128));
    try t.expect(!fits(max, 1, 127));
    try t.expect(!fits(1, 0, 2000));
    try t.expect(scaled(0, 128, max));
    try t.expect(!scaled(1, 128, max));
    try t.expect(scaled(1, 127, max));
    try t.expect(!scaled(2, 127, max));
    try t.expectError(error.InvalidScale, Powers.init(1, 3, 0));
    try t.expectError(error.Overflow, Powers.init(2, 2, max));
}
