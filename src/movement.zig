//! §7.1. Signed exterior maps in the ordered subset bases and finite
//! endpoint interpolation. Logs here are measured in bits per unit length.
pub const grid = @import("interpolate.zig");
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const comb = @import("combinatorics.zig");
const Matrix = @import("matrix.zig").Matrix;
const Ops = @import("algebra.zig").Ops;

/// Left multiplication by e_i from degree d to degree d+1.
pub fn create(comptime K: type, a: Allocator, p: usize, d: usize, i: usize) !Matrix(K) {
    if (i >= p or d >= p) return error.InvalidIndex;
    var out = try Matrix(K).init(a, try comb.binomial(p, d + 1), try comb.binomial(p, d));
    errdefer out.deinit();
    const word = try a.alloc(usize, d + 1);
    defer a.free(word);
    for (0..out.cols) |col| {
        try comb.subset(p, col, word[0..d]);
        var pos: usize = 0;
        while (pos < d and word[pos] < i) pos += 1;
        if (pos < d and word[pos] == i) continue;
        std.mem.copyBackwards(usize, word[pos + 1 ..], word[pos..d]);
        word[pos] = i;
        out.set(try comb.subsetIndex(p, word), col, try Ops(K).fromInt(if (pos % 2 == 0) 1 else -1));
    }
    return out;
}

/// Contraction by e_j* on the exterior power of degree d.
pub fn contract(comptime K: type, a: Allocator, p: usize, d: usize, j: usize) !Matrix(K) {
    if (d == 0) return error.InvalidIndex;
    var dual = try create(K, a, p, d - 1, j);
    defer dual.deinit();
    return dual.transpose(a);
}

pub const Branch = enum { create_first, contract_first };

/// A single branch in the identity D_j L_i + L_i D_j = δ_ij I.
pub fn transfer(comptime K: type, a: Allocator, p: usize, d: usize, i: usize, j: usize, branch: Branch) !Matrix(K) {
    if (d == 0 or d >= p) return error.InvalidIndex;
    var L = try create(K, a, p, if (branch == .create_first) d else d - 1, i);
    defer L.deinit();
    var D = try contract(K, a, p, if (branch == .create_first) d + 1 else d, j);
    defer D.deinit();
    return if (branch == .create_first) D.mul(a, L) else L.mul(a, D);
}

pub const Split = struct {
    p: usize,
    d: usize,
    up: f64,
    down: f64,

    /// p = 2^h. No binomial coefficient has to fit in a machine word.
    pub fn init(h: u8, c: f64) !Split {
        if (h == 0 or h >= @bitSizeOf(usize) or !math.isFinite(c) or @abs(c) > @as(f64, @floatFromInt(h))) return error.InvalidParameter;
        const p = @as(usize, 1) << @intCast(h);
        const half: usize = @intFromFloat(@ceil(@as(f64, @floatFromInt(p)) / (1 + @exp2(@abs(c)))));
        const d = if (c < 0) p - half else half;
        const x: f64 = @floatFromInt(d);
        const y: f64 = @floatFromInt(p - d);
        return .{ .p = p, .d = d, .up = @log2(y / (x + 1)), .down = @log2(x / (y + 1)) };
    }

    pub fn wireBits(self: Split) !f64 {
        return try comb.logBinomial(self.p, self.d) / math.ln2;
    }
};

pub const Interval = struct {
    left: f64,
    right: f64,

    /// Follow a path of midpoint splits. The create-first summand updates
    /// the upper endpoint, and contract-first updates the lower one.
    pub fn path(h: u8, choices: []const Branch) !Interval {
        _ = try Split.init(h, 0);
        const bits: f64 = @floatFromInt(h);
        var it: Interval = .{ .left = -bits, .right = bits };
        for (choices) |branch| {
            const mid = (it.left + it.right) / 2;
            if (it.left == mid or it.right == mid) return error.PrecisionLoss;
            switch (branch) {
                .create_first => it.right = mid,
                .contract_first => it.left = mid,
            }
        }
        return it;
    }

    /// Final split at r with marginal t. Costs include the parent's move
    /// to the chosen endpoint and subtract the returned wire.
    pub fn finish(it: Interval, h: u8, t: f64, branch: Branch) ![2]f64 {
        if (!math.isFinite(t) or t < 0 or t > 1 or !math.isFinite(it.left) or it.left > it.right or it.left < -@as(f64, @floatFromInt(h))) return error.InvalidParameter;
        const s = try Split.init(h, it.right);
        const move = switch (branch) {
            .create_first => (1 - t) * s.up,
            .contract_first => t * s.down,
        };
        return switch (branch) {
            .create_first => .{ move - it.left, move },
            .contract_first => .{ move, move + it.right },
        };
    }
};

test "all exterior branches on five letters return an independent wire" {
    const a = std.testing.allocator;
    for (1..5) |d| for (0..5) |i| for (0..5) |j| {
        var u = try transfer(i64, a, 5, d, i, j, .create_first);
        defer u.deinit();
        var v = try transfer(i64, a, 5, d, i, j, .contract_first);
        defer v.deinit();
        var z = try u.add(a, v);
        defer z.deinit();
        for (0..z.rows) |r| for (0..z.cols) |c| {
            try std.testing.expectEqual(@as(i64, @intFromBool(i == j and r == c)), z.get(r, c));
        };
    };
}

test "the signed split bound is uniform and the endpoint expectation cancels" {
    for (1..11) |h| for (0..8 * h + 1) |i| {
        const c = @as(f64, @floatFromInt(i)) / 4 - @as(f64, @floatFromInt(h));
        const s = try Split.init(@intCast(h), c);
        try std.testing.expect(s.up <= c + 1 + 1e-12 and s.down <= -c + 1 + 1e-12);
        try std.testing.expect(try s.wireBits() > 0);
    };
    const it = try Interval.path(6, &.{ .contract_first, .create_first, .create_first });
    try std.testing.expectEqual(1.5, it.right - it.left);
    for ([_]Branch{ .create_first, .contract_first }) |b| {
        const cost = try it.finish(6, 0.3, b);
        try std.testing.expect(0.7 * cost[0] + 0.3 * cost[1] <= (it.right - it.left) + 1);
    }
}
