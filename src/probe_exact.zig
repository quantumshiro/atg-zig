//! Exact comparisons on the g⁻² grid. Distances are nonnegative integer
//! numerators. Scale is rational and `power` stands for the integer Wp₀.
//! The denominators below retain their factors to simplify Lean replay.
const std = @import("std");
const math = std.math;
const Blueprint = @import("probe_plan.zig").Blueprint;
const word = @import("probe_plan.zig").word;

pub const Scale = struct {
    num: u64 = 1,
    den: u64 = 1,

    pub fn validate(s: Scale) !void {
        if (s.num == 0 or s.num > s.den) return error.InvalidScale;
    }
};

/// Exact sufficient numerical conditions in Probe.Dyadic.Large.
/// The geometric tolerance and the radius M are separate hypotheses.
pub fn large(b: Blueprint, k: usize, power: u8) !bool {
    if (k == 0 or power <= b.w) return error.InvalidParameter;
    const w: u256 = b.w;
    return 10 + 2 * @as(u128, k) <= b.w and b.d >= 74 and
        1152 * @as(u256, k) * w * w * w * w <= (@as(u256, 1) << @intCast(power - b.w));
}

pub const Ratio = struct {
    num: i1024,
    den: i1024,
    pub fn order(x: Ratio, y: Ratio) math.Order {
        return math.order(@as(i2048, x.num) * y.den, @as(i2048, y.num) * x.den);
    }
    pub fn toFloat(x: Ratio) f64 {
        const n: u10 = @intCast(896 -| @clz(@abs(x.num)));
        const d: u10 = @intCast(896 -| @clz(@abs(x.den)));
        const top: f64 = @floatFromInt(@as(u128, @intCast(@abs(x.num) >> n)));
        const bottom: f64 = @floatFromInt(@as(u128, @intCast(@abs(x.den) >> d)));
        const value = math.ldexp(top / bottom, @as(i32, n) - d);
        return if ((x.num < 0) != (x.den < 0)) -value else value;
    }
};

pub const Moments = struct { squared: u256 = 0, hinge: u256 = 0, data: u256 = 0 };
pub const Report = struct {
    value: Ratio,
    excess: Ratio,
    divergence: Ratio,
    padding: Ratio,
    margin: Ratio,
    heavy: bool,
};

fn square(x: u128) u256 {
    return @as(u256, x) * x;
}
fn gap(u: u128, v: u128) u128 {
    return @max(u, v) - @min(u, v);
}

/// The checked count forces 2knN < 2^64 and g < 64. This bounds each
/// grid numerator by 2^77 and each sum of squares by 2^218. A signed
/// hinge change costs at most 2(M+1)g^4. The common denominators and
/// the comparison with 2^(-Wp₀) therefore fit in 1024 signed bits.
pub const Grid = struct {
    g: u64,
    k: usize,
    w: u8,
    m: usize,
    power: u8,
    n: usize,
    moves: usize,
    tiles: usize,
    count: usize,
    step: u128,
    pivot: u128,
    d4: u256,
    w4: u256,
    box: u256,

    pub fn init(g: u64, k: usize, w: u8, m: usize, power: u8) !Grid {
        if (g == 0 or k == 0 or m == 0 or power <= w) return error.InvalidParameter;
        const s = try Blueprint.init(g, w);
        const n = try word(g);
        const moves = math.cast(usize, s.moves) orelse return error.Overflow;
        const tiles = try math.mul(usize, n, moves);
        const pairs = try math.mul(usize, try math.mul(usize, 2, k), tiles);
        const count = try math.add(usize, n, pairs);
        const step = @as(u128, g) * g;
        const base = square(moves) + 2 * @as(u256, k) * moves * square(@as(u128, m) + 1);
        return .{ .g = g, .k = k, .w = w, .m = m, .power = power, .n = n, .moves = moves, .tiles = tiles, .count = count, .step = step, .pivot = step * m, .d4 = square(s.d * s.d), .w4 = square(@as(u128, w) * w), .box = base };
    }

    pub fn coefficient(p: Grid) Ratio {
        return .{ .num = 1, .den = p.w4 * p.box };
    }
    pub fn corePadding(p: Grid) Ratio {
        return .{ .num = (1 + 2 * @as(i1024, p.k)) * p.moves, .den = @as(i1024, 1) << p.power };
    }

    pub fn check(p: Grid, i: usize, x: u128) !void {
        if (i >= p.count) return error.InvalidIndex;
        if (x > if (i < p.n) p.moves * p.step else p.pivot + p.step) return error.OutsideBox;
    }

    pub fn mark(p: Grid, s: Scale, signed: []const u128) !?usize {
        try s.validate();
        if (signed.len != 2 * p.k) return error.InvalidShape;
        var result: ?usize = null;
        for (signed, 0..) |x, i| {
            try p.check(p.n + i, x);
            const v = x -| p.pivot;
            if (result == null and 4 * @as(u512, p.k) * s.num * p.d4 * square(v) >= @as(u512, s.den) * square(p.step)) result = i;
        }
        return result;
    }

    pub fn marks(p: Grid, s: Scale, x: []const u128, output: []?usize) !void {
        if (x.len != p.count or output.len != p.tiles) return error.InvalidShape;
        for (x[0..p.n], 0..) |u, i| try p.check(i, u);
        const width = 2 * p.k;
        for (output, 0..) |*slot, i| slot.* = try p.mark(s, x[p.n + i * width ..][0..width]);
    }

    pub fn moments(p: Grid, x: []const u128) !Moments {
        if (x.len != p.count) return error.InvalidShape;
        var result = Moments{};
        for (x, 0..) |u, i| {
            try p.check(i, u);
            result.squared += square(u);
            if (i < p.n) result.data += u else result.hinge += square(u -| p.pivot);
        }
        return result;
    }

    fn price(p: Grid, q: Moments) Ratio {
        return .{ .num = @as(i1024, p.moves) * q.squared + @as(i1024, p.d4) * p.box * q.hinge, .den = @as(i1024, p.w4) * p.box * p.moves * p.n * square(p.step) };
    }

    pub fn gradient(p: Grid, i: usize, x: u128) !Ratio {
        try p.check(i, x);
        const v = if (i < p.n) 0 else x -| p.pivot;
        return .{ .num = 2 * (@as(i1024, p.moves) * x + @as(i1024, p.d4) * p.box * v), .den = @as(i1024, p.w4) * p.box * p.moves * p.step };
    }

    pub fn penalty(p: Grid, s: Scale) !Ratio {
        try s.validate();
        const w2 = @as(i1024, p.w) * p.w;
        const d8 = @as(i1024, p.d4) * p.d4;
        if (d8 * s.num < s.den) return .{ .num = d8, .den = w2 };
        return .{ .num = s.den, .den = w2 * s.num };
    }

    pub fn divergence(p: Grid, y: []const u128, x: []const u128) !Ratio {
        if (x.len != p.count or y.len != p.count) return error.InvalidShape;
        var q = Moments{};
        for (x, y, 0..) |u, v, i| {
            try p.check(i, u);
            try p.check(i, v);
            q.squared += square(gap(u, v));
            if (i < p.n) continue;
            q.hinge += if (u <= p.pivot) square(v -| p.pivot) else if (v >= p.pivot) square(gap(u, v)) else @as(u256, u - p.pivot) * ((u - p.pivot) + 2 * (p.pivot - v));
        }
        return p.price(q);
    }

    pub fn inspect(p: Grid, s: Scale, x: []const u128, y: []const u128, probes: usize) !Report {
        try s.validate();
        if (probes > p.tiles) return error.InvalidShape;
        const q = try p.moments(x);
        const f = p.price(q);
        const j = try p.penalty(s);
        var excess = Ratio{ .num = f.num * j.den - j.num * f.den, .den = f.den * j.den };
        if (s.num == s.den) {
            const den = @as(i1024, p.step) * p.n;
            const data = Ratio{ .num = @as(i1024, q.data) - den, .den = den };
            if (data.order(excess) == .gt) excess = data;
        }
        const d = try p.divergence(y, x);
        const pad = Ratio{ .num = probes, .den = @as(i1024, p.n) << p.power };
        const mult = 2 * @as(i1024, s.den) * d.den;
        return .{ .value = f, .excess = excess, .divergence = d, .padding = pad, .margin = .{ .num = @as(i1024, s.num) * d.num * pad.den - mult * pad.num, .den = mult * pad.den }, .heavy = @as(u1024, s.num) * q.hinge * p.d4 >= @as(u1024, s.den) * p.tiles * square(p.step) };
    }
};

test "rational marks, exact ties and a hinge crossing in both directions" {
    const t = std.testing;
    const p = try Grid.init(2, 1, 1, 7, 2);
    try t.expectEqual(0, (try p.mark(.{ .num = 1, .den = 4 }, &.{ 29, 30 })).?);
    try t.expectEqual(1, (try p.mark(.{ .num = 1, .den = 5 }, &.{ 29, 30 })).?);
    try t.expectEqual(null, try p.mark(.{ .num = 1, .den = 17 }, &.{ 29, 30 }));
    const x: [156]u128 = @splat(29);
    var y: [156]u128 = @splat(26);
    y[8] = 32;
    const report = try p.inspect(.{}, &x, &y, 3);
    try t.expect(report.heavy);
    try t.expect(report.excess.num > 0);
    try t.expectEqual(.eq, report.padding.order(.{ .num = 3, .den = 16 }));
    try t.expectEqual(.eq, (try p.penalty(.{ .num = 1, .den = 1000 })).order(.{ .num = 256, .den = 1 }));
    try t.expectError(error.OutsideBox, p.mark(.{}, &.{ 30, 33 }));
    try t.expectError(error.InvalidScale, p.penalty(.{ .den = 0 }));
    try t.expect((try p.divergence(&y, &x)).order(try p.divergence(&x, &y)) != .eq);
    try t.expect(report.margin.toFloat() > 0);
}

test "unmaterialized dyadics can meet the sufficient numerical budget" {
    const t = std.testing;
    const b = try Blueprint.init(1_000_000, 112);
    try t.expect(try large(b, 1, 165));
    try t.expect(!try large(b, 1, 120));
    try t.expectError(error.InvalidParameter, large(b, 1, 109));
}
