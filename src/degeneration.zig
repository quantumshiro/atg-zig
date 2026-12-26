//! Finite digit encodings, Laurent exponents and exceptional columns (§17.3).
//! Scalars are numbered u + U v. A routed state carries z and the high
//! digit of v on the detour, and the low digit of v on the chord.
const std = @import("std");
const math = std.math;
const alg = @import("algebra.zig");
const Matrix = @import("matrix.zig").Matrix;
const Allocator = std.mem.Allocator;
const I = i128;
pub const Encoded = struct { z: u32, high: u32, chord: u32, gamma: I };
pub const Transition = struct { out: u64, proposed: u64, weight: I, exponent: I };
pub const Reset = struct { out: u64, ambiguous: bool, weight: I, exponent: I };

pub const Split = struct {
    u: u32,
    v: u32,
    h: u32,
    pub fn validate(s: Split) !void {
        if (s.u == 0 or s.v == 0 or s.h == 0 or s.v % s.h != 0) return error.InvalidSplit;
    }
    pub fn order(s: Split) u64 {
        return @as(u64, s.u) * s.v;
    }
    /// Factor list of the cyclic order. Return null when the entire scalar
    /// must be carried by the detour. No factorization oracle is needed.
    pub fn choose(factors: []const u32, lambda: u32) !?Split {
        if (lambda == 0) return error.InvalidParameter;
        var d: u64 = 1;
        for (factors) |f| {
            if (f < 2) return error.InvalidFactor;
            d = try math.mul(u64, d, f);
        }
        var first: u64 = 1;
        var i: usize = 0;
        while (@as(u128, first) * first < @as(u128, d) * lambda and i < factors.len) : (i += 1) first *= factors[i];
        const second = d / first;
        if (second < lambda or @as(u128, first) < @as(u128, lambda) * second) return null;
        var high: u64 = 1;
        while (high < lambda) : (i += 1) high *= factors[i];
        return .{ .u = math.cast(u32, first) orelse return error.Overflow, .v = math.cast(u32, second) orelse return error.Overflow, .h = math.cast(u32, high) orelse return error.Overflow };
    }
    pub fn detourBits(s: Split) !f64 {
        try s.validate();
        return @log2(@as(f64, @floatFromInt(@as(u64, s.u) * s.h)));
    }

    const Parts = struct { u: I, v: I, up: I, vp: I, lo: I, hi: I };
    fn parts(s: Split, x: u64, mask: u64) !Parts {
        try s.validate();
        if (x >= s.order() or mask >= s.order()) return error.InvalidIndex;
        const y = @mod(@as(I, x) + mask, s.order());
        const a0 = mask % s.u;
        const up = @mod(y, s.u);
        return .{ .u = x % s.u, .v = x / s.u, .up = up, .vp = @divFloor(y, s.u), .lo = if (up < a0) 0 else a0, .hi = if (up < a0) a0 else s.u };
    }
    /// Equations (17.8) and (17.9), including wrap within each carry interval.
    pub fn encode(s: Split, x: u64, mask: u64, l: i32) !Encoded {
        const p = try s.parts(x, mask);
        const z = p.lo + @mod(p.up - p.lo + @as(I, l) * p.vp, p.hi - p.lo);
        const bin = s.v / s.h;
        return .{ .z = @intCast(z), .high = @intCast(@divFloor(p.v, bin)), .chord = @intCast(@mod(p.v, bin)), .gamma = -2 * p.vp * z + @as(I, l) * p.vp * p.vp + 2 * p.v * (p.up - p.u) };
    }
    pub fn decode(s: Split, z: u32, high: u32, chord: u32, mask: u64, l: i32) !u64 {
        try s.validate();
        const bin = s.v / s.h;
        if (z >= s.u or high >= s.h or chord >= bin or mask >= s.order()) return error.InvalidIndex;
        const a0 = mask % s.u;
        const carry = z < a0;
        const lo: I = if (carry) 0 else a0;
        const hi: I = if (carry) a0 else s.u;
        const v = @as(I, high) * bin + chord;
        const vp = @mod(v + mask / s.u + @as(I, @intFromBool(carry)), s.v);
        const up = lo + @mod(@as(I, z) - lo - @as(I, l) * vp, hi - lo);
        return @intCast(@mod(up - a0, s.u) + s.u * v);
    }
    pub fn exceptional(s: Split, x: u64, mask: u64, l: i32) !bool {
        const p = try s.parts(x, mask);
        const margin = 10 * (1 + @as(I, @abs(l))) * s.v;
        return p.up - p.lo < margin or p.hi - 1 - p.up < margin;
    }
    /// One allowed read transition. The physical block sees proposed, the
    /// physical parameter weight is t^weight. exponent includes decoding.
    pub fn read(s: Split, x: u64, mask: u64, l: i32, j: u32) !?Transition {
        const src = try s.encode(x, mask, l);
        const i = @as(I, src.z) - @as(I, l) * j;
        const w = @as(I, src.z) + j;
        if (j >= s.v or i < 0 or i >= s.u or w >= s.u) return null;
        const next = try math.add(i32, l, 1);
        const out = try s.decode(@intCast(w), src.high, src.chord, mask, next);
        const dst = try s.encode(out, mask, next);
        const weight = @as(I, j) * j;
        return .{ .out = out, .proposed = @intCast(i + @as(I, s.u) * j), .weight = weight, .exponent = weight + dst.gamma - src.gamma };
    }
    /// The reset sees the high bin only. For an ambiguous bin the lower
    /// endpoint breaks the tie, and that column must be repaired.
    pub fn reset(s: Split, x: u64, mask: u64) !Reset {
        const src = try s.encode(x, mask, 0);
        const carry = src.z < mask % s.u;
        const delta: I = mask / s.u + @as(I, @intFromBool(carry));
        const threshold = @as(I, s.v) - delta;
        const width = s.v / s.h;
        const lo = @as(I, src.high) * width;
        const d1 = if (lo >= threshold) delta - s.v else delta;
        const u = @mod(@as(I, src.z) - mask % s.u, s.u);
        const out = try s.decode(@intCast(u), src.high, src.chord, 0, 0);
        const dst = try s.encode(out, 0, 0);
        const weight = -2 * d1 * src.z;
        return .{ .out = out, .ambiguous = lo < threshold and threshold < lo + width, .weight = weight, .exponent = weight + dst.gamma - src.gamma };
    }
    /// Decoded, repaired scalar read for a supplied specialization. At zero
    /// this returns its Laurent limit. blocks are indexed by translated label.
    pub fn specialization(s: Split, comptime K: type, a: Allocator, mask: u64, l: i32, blocks: []const K, t: K) !Matrix(K) {
        try s.validate();
        if (blocks.len != s.order() or mask >= s.order()) return error.InvalidShape;
        var out = try Matrix(K).init(a, blocks.len, blocks.len);
        errdefer out.deinit();
        const R = alg.Ops(K);
        for (0..blocks.len) |x| {
            if (try s.exceptional(x, mask, l)) {
                out.set(x, x, blocks[@intCast((@as(u128, x) + mask) % blocks.len)]);
                continue;
            }
            for (0..s.v) |j| if (try s.read(x, mask, l, @intCast(j))) |tr| {
                const exp = math.cast(usize, tr.exponent) orelse return error.InvalidExponent;
                const row: usize = @intCast(tr.out);
                const term = try R.mul(try R.pow(t, exp), blocks[@intCast(tr.proposed)]);
                out.set(row, x, try R.add(out.get(row, x), term));
            };
        }
        return out;
    }
};

/// D(1-P)+AP+K in the decoded basis. The added matrix has rank at
/// most rank(K)+rank(P), even if D has poles in every exceptional column.
pub fn repair(comptime K: type, a: Allocator, d: Matrix(K), desired: Matrix(K), correction: Matrix(K), exceptional_columns: []const bool) !Matrix(K) {
    if (d.cols != exceptional_columns.len or desired.cols != d.cols or desired.rows != d.rows or correction.rows != d.rows or correction.cols != d.cols) return error.InvalidShape;
    var out = try Matrix(K).init(a, d.rows, d.cols);
    errdefer out.deinit();
    for (0..d.rows) |i| for (exceptional_columns, 0..) |bad, j| {
        out.set(i, j, try alg.Ops(K).add(if (bad) desired.get(i, j) else d.get(i, j), correction.get(i, j)));
    };
    return out;
}

test "translated encodings, carry intervals and the unique surviving proposal" {
    const s: Split = .{ .u = 251, .v = 4, .h = 2 };
    var regular: usize = 0;
    for ([_]u64{ 0, 1, 123, 417, 999 }) |mask| {
        var bad: usize = 0;
        for (0..s.order()) |x| {
            const r = try s.reset(x, mask);
            try std.testing.expectEqual(x, r.out);
            if (!r.ambiguous) try std.testing.expectEqual(0, r.exponent) else bad += 1;
            for ([_]i32{ -2, -1, 0, 1, 2 }) |l| {
                const e = try s.encode(x, mask, l);
                try std.testing.expectEqual(x, try s.decode(e.z, e.high, e.chord, mask, l));
                if (try s.exceptional(x, mask, l)) continue;
                regular += 1;
                var zeros: usize = 0;
                const goal = (x + mask) % s.order();
                for (0..s.v) |j| if (try s.read(x, mask, l, @intCast(j))) |tr| {
                    const v = @as(I, j) - goal / s.u;
                    try std.testing.expectEqual(v * v, tr.exponent);
                    if (tr.exponent == 0) {
                        zeros += 1;
                        try std.testing.expectEqual(goal, tr.proposed);
                        try std.testing.expectEqual(x, tr.out);
                    }
                };
                try std.testing.expectEqual(1, zeros);
            }
        }
        try std.testing.expect(bad * s.h <= 2 * s.order());
    }
    try std.testing.expect(regular > 1000);
    const split = (try Split.choose(&.{ 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2 }, 4)).?;
    try std.testing.expect(split.u >= 4 * split.v and split.h >= 4);
    try std.testing.expectEqual(9, try split.detourBits());
    try std.testing.expectEqual(null, try Split.choose(&.{ 2, 2 }, 4));
}
test "taking the limit after column repair" {
    const a = std.testing.allocator;
    const s: Split = .{ .u = 101, .v = 2, .h = 1 };
    var blocks: [202]i64 = undefined;
    for (&blocks, 0..) |*v, i| v.* = @intCast(i + 1);
    var m = try s.specialization(i64, a, 3, 0, &blocks, 0);
    defer m.deinit();
    for (0..m.rows) |i| for (m.row(i), 0..) |x, j| {
        try std.testing.expectEqual(if (i == j) blocks[(i + 3) % blocks.len] else 0, x);
    };
    var d = try Matrix(i64).fromSlice(a, 2, 2, &.{ 1, 99, 3, 99 });
    defer d.deinit();
    var goal = try Matrix(i64).identity(a, 2);
    defer goal.deinit();
    var y = try repair(i64, a, d, goal, goal, &.{ false, true });
    defer y.deinit();
    try std.testing.expectEqualSlices(i64, &.{ 2, 0, 3, 2 }, y.data);
}
