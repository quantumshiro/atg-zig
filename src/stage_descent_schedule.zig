//! Integer schedule for Lemma 14.1. Comparisons against fractional
//! powers use exact integer roots. The table sizes 2^g w(g) and
//! 2^(13i) W₀ stay factored until a caller asks to materialize them.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const Big = math.big.int.Managed;

pub const Rounding = enum { down, up };

/// A nonnegative rational power. 0^0 is not used by the schedule.
pub const Power = struct {
    p: u32,
    q: u16,

    pub fn init(p: u32, q: u16) !Power {
        if (q == 0) return error.InvalidParameter;
        if (p == 0) return .{ .p = 0, .q = 1 };
        const g = math.gcd(p, @as(u32, q));
        return .{ .p = p / g, .q = @intCast(q / g) };
    }

    /// Return floor or ceil of x^(p/q), with no floating-point branch.
    pub fn apply(r: Power, a: A, x: usize, round: Rounding) !u128 {
        const f = try Power.init(r.p, r.q);
        if (f.p == 0) return 1;
        if (x < 2) return x;
        const floor_log = @as(u64, math.log2_int(usize, x)) * f.p;
        if (floor_log >= 128 * @as(u64, f.q)) return error.Overflow;
        if (f.q == 1) return math.powi(u128, x, f.p);
        if (math.isPowerOfTwo(x) and floor_log % f.q == 0)
            return @as(u128, 1) << @intCast(floor_log / f.q);
        var y = try Big.initSet(a, x);
        defer y.deinit();
        try y.pow(&y, f.p);
        const size = (y.bitCountAbs() - 1) / f.q;
        if (size >= 128) return error.Overflow;
        var trial = try Big.init(a);
        defer trial.deinit();
        var low: u128 = @as(u128, 1) << @intCast(size);
        var high: u128 = if (size == 127) math.maxInt(u128) else 2 * low - 1;
        while (low < high) {
            const mid = low + (high - low) / 2 + 1;
            try trial.set(mid);
            try trial.pow(&trial, f.q);
            switch (trial.order(y)) {
                .gt => high = mid - 1,
                .eq => return mid,
                .lt => low = mid,
            }
        }
        if (round == .down) return low;
        try trial.set(low);
        try trial.pow(&trial, f.q);
        return math.add(u128, low, @intFromBool(trial.order(y) != .eq));
    }
};

pub const Factored = struct {
    coefficient: u128,
    exponent: usize,

    pub fn value(t: Factored) !u128 {
        if (t.coefficient == 0) return 0;
        if (t.exponent >= 128 or @clz(t.coefficient) < t.exponent) return error.Overflow;
        return t.coefficient << @intCast(t.exponent);
    }
};

pub const Parameters = struct {
    first: usize,
    cutoff: usize,
    /// The shrink factor is 2^-w.
    w: u8,
    b0: usize,
    d: Power,
    kappa: Power,

    /// h = 2^n. This initializer enforces the asymptotic condition 13/w < κ.
    /// The explicit constructor is also usable for smaller replay examples.
    pub fn paper(n: u8, A0: usize, w: u8, b0: usize, d: Power, kappa: Power) !Parameters {
        if (n >= @bitSizeOf(usize)) return error.Overflow;
        const h = @as(usize, 1) << @intCast(n);
        const offset = try math.mul(usize, n, try math.add(usize, A0, 10));
        if (offset >= h) return error.HeightTooSmall;
        if (13 * @as(u64, kappa.q) >= @as(u64, w) * kappa.p) return error.InsufficientSlack;
        const params = Parameters{
            .first = h - offset,
            .cutoff = @as(usize, n) * n,
            .w = w,
            .b0 = b0,
            .d = d,
            .kappa = kappa,
        };
        try params.check();
        return params;
    }

    fn check(p: Parameters) !void {
        if (p.first == 0 or p.cutoff < 2 or p.w == 0 or p.d.p == 0 or
            @as(u64, p.d.p) * 10 >= p.d.q or p.kappa.p == 0 or
            p.kappa.p >= p.kappa.q) return error.InvalidParameter;
    }

    fn shorter(p: Parameters, g: usize) !usize {
        if (p.w >= @bitSizeOf(usize)) return error.HeightTooSmall;
        const shrunk = g >> @intCast(p.w);
        if (shrunk <= p.b0) return error.HeightTooSmall;
        return shrunk - p.b0;
    }
};

pub const Level = struct {
    height: usize,
    child: usize,
    width: u128,
    delay: usize,
    /// Index of the first later scheduled height below the threshold.
    /// A null index marks a fallback to an exact off-schedule verification.
    due: ?usize,
    budget_shift: usize,

    pub fn volume(l: Level) Factored {
        return .{ .coefficient = l.width, .exponent = l.height };
    }
    pub fn budget(l: Level, initial: u128) Factored {
        return .{ .coefficient = initial, .exponent = l.budget_shift };
    }
};

pub const Schedule = struct {
    allocator: A,
    levels: []Level,
    terminal: usize,
    cutoff: usize,

    pub fn deinit(s: *Schedule) void {
        s.allocator.free(s.levels);
        s.* = undefined;
    }
    pub fn init(a: A, p: Parameters) !Schedule {
        try p.check();
        var levels: std.ArrayList(Level) = .empty;
        defer levels.deinit(a);
        const exponent = try Power.init(p.kappa.q + p.kappa.p, p.kappa.q);
        const threshold = try Power.init(p.d.q - p.d.p, p.d.q);
        var g = p.first;
        while (g >= p.cutoff) {
            const child = try p.shorter(g);
            const i = levels.items.len;
            try levels.append(a, .{
                .height = g,
                .child = child,
                .width = try exponent.apply(a, g, .up),
                .delay = 0,
                .due = null,
                .budget_shift = i * 13,
            });
            g = child;
        }
        for (levels.items, 0..) |*l, i| {
            const ceiling = try threshold.apply(a, l.height, .up);
            const limit: usize = @intCast(try threshold.apply(a, l.height, .down));
            for (levels.items[i..], i + 1..) |next, due| {
                if (next.child <= limit) {
                    l.delay = next.child;
                    l.due = due;
                    break;
                }
            } else {
                if (limit >= p.cutoff) return error.InvalidDelay;
                l.delay = limit;
            }
            // The upper bound 2/t follows from delay ≤ g^(1-d).
            if (l.delay == 0 or (@as(u128, l.delay) << @intCast(p.w + 1)) < ceiling)
                return error.InvalidDelay;
        }
        return .{ .allocator = a, .levels = try levels.toOwnedSlice(a), .terminal = g, .cutoff = p.cutoff };
    }

    pub fn verify(s: Schedule, a: A, p: Parameters) !void {
        var expected = try Schedule.init(a, p);
        defer expected.deinit();
        if (s.terminal != expected.terminal or s.cutoff != p.cutoff or s.levels.len != expected.levels.len)
            return error.InvalidSchedule;
        for (s.levels, expected.levels) |l, r| if (!std.meta.eql(l, r)) return error.InvalidSchedule;
    }
};

test "exact roots bracket thresholds, including perfect powers and large integers" {
    const t = std.testing;
    const a = t.allocator;
    const r = try Power.init(21, 14);
    try t.expectEqual(3, r.p);
    try t.expectEqual(2, r.q);
    try t.expectEqual(64, try r.apply(a, 16, .up));
    try t.expectEqual(70, try r.apply(a, 17, .down));
    try t.expectEqual(71, try r.apply(a, 17, .up));
    const x: usize = (@as(usize, 1) << 60) - 1;
    const half = try Power.init(1, 2);
    try t.expectEqual((@as(u128, 1) << 30) - 1, try half.apply(a, x, .down));
    try t.expectEqual(@as(u128, 1) << 30, try half.apply(a, x, .up));
    try t.expectError(error.Overflow, (try Power.init(11, 5)).apply(a, x, .down));
    try t.expectError(error.InvalidParameter, Power.init(1, 0));
}

test "scheduled and off-schedule exact delays and symbolic volume" {
    const t = std.testing;
    const a = t.allocator;
    const params = Parameters{
        .first = 4096,
        .cutoff = 32,
        .w = 2,
        .b0 = 1,
        .d = try Power.init(1, 25),
        .kappa = try Power.init(9, 100),
    };
    var s = try Schedule.init(a, params);
    defer s.deinit();
    try s.verify(a, params);
    try t.expectEqual(4, s.levels.len);
    try t.expectEqual(14, s.terminal);
    try t.expectEqual(1023, s.levels[0].delay);
    try t.expectEqual(1, s.levels[0].due.?);
    try t.expectEqual(39, s.levels[3].budget_shift);
    try t.expectError(error.Overflow, s.levels[0].volume().value());
    try t.expectEqual(8192, try s.levels[1].budget(1).value());
    s.levels[0].delay += 1;
    try t.expectError(error.InvalidSchedule, s.verify(a, params));

    var mixed = params;
    mixed.first = 4095;
    mixed.w = 1;
    mixed.cutoff = 2048;
    mixed.d = try Power.init(9, 100);
    var r = try Schedule.init(a, mixed);
    defer r.deinit();
    try t.expectEqual(1, r.levels.len);
    try t.expectEqual(null, r.levels[0].due);
    try t.expect(r.levels[0].delay < r.terminal and r.terminal < mixed.cutoff);
}
