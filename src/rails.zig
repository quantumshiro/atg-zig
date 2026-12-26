//! Rail assignments, message packing, and the final cancellation (§15).
//! The finite controller takes an explicit list of terms. Deterministic
//! padding and two identical endpoint copies give one encoding per message.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const alg = @import("algebra.zig");
const D = alg.Dyadic;
const wide = @import("wide.zig");
const Sum = wide.Sum;
const mod = @import("modular.zig");
const Tensor = @import("tensor.zig").Tensor;
const layout = @import("layout.zig");

pub const Message = struct { from: usize, to: usize, bits: usize };
pub const Packing = struct {
    allocator: Allocator,
    /// Bit offsets into the common message string, in the original order.
    offsets: []usize,
    used: []bool,
    incidence: []usize,
    pub fn deinit(p: *Packing) void {
        p.allocator.free(p.offsets);
        p.allocator.free(p.used);
        p.allocator.free(p.incidence);
        p.* = undefined;
    }
    pub fn init(a: Allocator, factors: usize, quantum: usize, messages: []const Message, limit: usize, per_factor: usize) !Packing {
        if (quantum == 0 or factors == 0) return error.InvalidDimension;
        const offsets = try a.alloc(usize, messages.len);
        errdefer a.free(offsets);
        const loads = try a.alloc(usize, factors);
        errdefer a.free(loads);
        @memset(loads, 0);
        for (messages) |m| if (m.from >= factors or m.to >= factors) return error.InvalidIndex;
        var length: usize = 0;
        for (0..factors) |i| for (0..factors) |j| {
            const begin = length;
            for (messages, 0..) |m, k| if (m.from == i and m.to == j) {
                offsets[k] = length;
                length = try math.add(usize, length, m.bits);
            };
            const padded = try math.mul(usize, quantum, try math.divCeil(usize, length - begin, quantum));
            length = try math.add(usize, begin, padded);
            if (length > limit) return error.MessageCapacity;
            loads[i] = try math.add(usize, loads[i], padded);
            loads[j] = try math.add(usize, loads[j], padded);
            if (@max(loads[i], loads[j]) > per_factor) return error.PinCapacity;
        };
        const used = try a.alloc(bool, length);
        @memset(used, false);
        for (messages, offsets) |m, k| @memset(used[k..][0..m.bits], true);
        return .{ .allocator = a, .offsets = offsets, .used = used, .incidence = loads };
    }
    /// The two λ-bit strings must encode the same w. All unused bits,
    /// including unused tails outside the rounded length, are fixed to zero.
    pub fn accepts(p: Packing, sender: []const u1, receiver: []const u1) bool {
        if (sender.len != receiver.len or sender.len < p.used.len) return false;
        for (sender, receiver, 0..) |x, y, i| if (x != y or (x == 1 and (i >= p.used.len or !p.used[i]))) return false;
        return true;
    }
};

pub const Move = struct { task: usize, source: usize, destination: usize, axis: usize, first: usize, count: usize };
pub const Balance = struct {
    allocator: Allocator,
    factors: []usize,
    moves: []Move,
    pub fn deinit(b: *Balance) void {
        b.allocator.free(b.factors);
        b.allocator.free(b.moves);
        b.* = undefined;
    }
};
fn bucket(x: usize, denominator: usize) !usize {
    // For ρ=1/denominator use integer half-open buckets [v,v+ceil(vρ)).
    if (x == 0) return 0;
    var lower: usize = 1;
    while (true) {
        const step = try math.divCeil(usize, lower, denominator);
        if (x - lower < step) return lower;
        lower += step;
    }
}
/// Rows of task loads have columns [work, rails per axis..., incident bits,
/// description]. Rail counts are measured in whole intervals. Keep tasks at
/// their assigned factors and move surplus rail intervals only.
pub fn balance(a: Allocator, tasks: []const []const usize, axes: usize, factors: usize, rho_den: usize) !Balance {
    if (factors == 0 or axes == 0 or rho_den == 0) return error.InvalidDimension;
    const dim = try math.add(usize, axes, 3);
    const buckets = try a.alloc(usize, try math.mul(usize, dim, tasks.len));
    defer a.free(buckets);
    const assignment = try a.alloc(usize, tasks.len);
    errdefer a.free(assignment);
    for (tasks, 0..) |row, i| {
        if (row.len != dim) return error.InvalidShape;
        const key = buckets[i * dim ..][0..dim];
        for (row, key) |v, *x| x.* = try bucket(v, rho_den);
        var earlier: usize = 0;
        for (0..i) |j| if (std.mem.eql(usize, key, buckets[j * dim ..][0..dim])) {
            earlier += 1;
        };
        assignment[i] = earlier % factors;
    }
    const loads = try a.alloc(usize, factors);
    defer a.free(loads);
    var moves: std.ArrayList(Move) = .empty;
    errdefer moves.deinit(a);
    for (0..axes) |axis| {
        @memset(loads, 0);
        var total: usize = 0;
        for (tasks, assignment) |row, f| {
            const v = row[axis + 1];
            loads[f] = try math.add(usize, loads[f], v);
            total = try math.add(usize, total, v);
        }
        if (total % factors != 0) return error.UnevenRails;
        const target = total / factors;
        var dest: usize = 0;
        for (tasks, assignment, 0..) |row, source, i| {
            var first: usize = 0;
            while (loads[source] > target and first < row[axis + 1]) {
                while (dest < factors and loads[dest] >= target) dest += 1;
                if (dest == factors) return error.UnevenRails;
                const count = @min(loads[source] - target, target - loads[dest], row[axis + 1] - first);
                try moves.append(a, .{ .task = i, .source = source, .destination = dest, .axis = axis, .first = first, .count = count });
                loads[source] -= count;
                loads[dest] += count;
                first += count;
            }
        }
    }
    return .{ .allocator = a, .factors = assignment, .moves = try moves.toOwnedSlice(a) };
}

/// Binary axes ordered [left₀,right₀,left₁,right₁,...].
pub fn identity(a: Allocator, rails: usize) !Tensor(D) {
    if (rails >= @bitSizeOf(usize) / 2) return error.Overflow;
    const dims = try a.alloc(usize, 2 * rails);
    defer a.free(dims);
    @memset(dims, 2);
    const y = try Tensor(D).init(a, dims);
    for (0..@as(usize, 1) << @intCast(rails)) |i| {
        var index: usize = 0;
        for (0..rails) |j| index = index * 4 + 3 * ((i >> @intCast(j)) & 1);
        y.data[index] = D.one;
    }
    return y;
}

pub const Term = struct {
    integer: Tensor(i128),
    exponent: i32,
    /// Permute pairs of axes, keeping each pair's two ends together.
    rails: []const usize,
};
/// Evaluate the descriptor sum, optionally with the identity branch.
/// Distinct equal terms retain their multiplicities.
pub fn execute(a: Allocator, e: usize, terms: []const Term, add_identity: bool) !Tensor(D) {
    var out = try identity(a, e);
    errdefer out.deinit();
    if (!add_identity) @memset(out.data, D.zero);
    for (terms) |t| {
        if (!std.mem.eql(usize, out.dims, t.integer.dims)) return error.InvalidShape;
        try layout.permutation(e, t.rails);
        for (out.data, 0..) |*v, i| {
            var index: usize = 0;
            for (t.rails) |j| index = index * 4 + ((i >> @intCast(2 * (e - 1 - j))) & 3);
            v.* = try v.add(try D.init(t.integer.data[index], t.exponent));
        }
    }
    return out;
}
pub const Recovery = struct {
    components: Tensor(mod.Triple),
    denominator_bits: u32,
    pub fn deinit(r: *Recovery) void {
        r.components.deinit();
        r.* = undefined;
    }
};
/// Check Z=I+F and (15.1),(15.2) entrywise. The second error has sign
/// F-Zhat in the paper, so it is subtracted in the final decomposition.
/// This routine does not infer a spectral inequality for C.
pub fn recover(a: Allocator, e: usize, z: Tensor(D), zhat: Tensor(D), f: Tensor(D), c: Tensor(D)) !Recovery {
    if (e == 0) return error.InvalidDimension;
    var id = try identity(a, e);
    defer id.deinit();
    if (!id.sameShape(z) or !id.sameShape(zhat) or !id.sameShape(f) or !id.sameShape(c)) return error.InvalidShape;
    var result = try Tensor(mod.Triple).init(a, id.dims);
    errdefer result.deinit();
    const bits: i32 = @intCast(e);
    var denominator: u32 = 0;
    for (id.data, z.data, zhat.data, f.data, c.data, result.data) |target, orig, short, plan, v, *dst| {
        if (!(try orig.sub(plan)).eql(target)) return error.IdentityMismatch;
        const first = try mod.split(try (try orig.sub(short)).sub(v), 100 * bits);
        if (!mod.small(first.low, 100 * bits)) return error.AccelerationMismatch;
        const second = try mod.split(try plan.sub(short), 20 * bits);
        if (!mod.small(second.low, 19 * bits)) return error.CompressionMismatch;
        dst.* = .{ .z = v, .high = try first.high.sub(second.high), .low = try first.low.sub(second.low) };
        if (!dst.high.multiple(20 * bits) or !mod.small(dst.low, 18 * bits)) return error.Inaccurate;
        denominator = @max(denominator, v.denominatorBits());
    }
    return .{ .components = result, .denominator_bits = denominator };
}

test "padded self messages and paired messages have exactly one encoding" {
    const a = std.testing.allocator;
    const messages = [_]Message{ .{ .from = 1, .to = 1, .bits = 2 }, .{ .from = 0, .to = 1, .bits = 1 }, .{ .from = 0, .to = 1, .bits = 2 } };
    var p = try Packing.init(a, 2, 4, &messages, 8, 12);
    defer p.deinit();
    try std.testing.expectEqualSlices(usize, &.{ 4, 0, 1 }, p.offsets);
    try std.testing.expectEqualSlices(usize, &.{ 4, 12 }, p.incidence);
    var x: [8]u1 = .{ 1, 0, 1, 0, 1, 1, 0, 0 };
    try std.testing.expect(p.accepts(&x, &x));
    x[7] = 1;
    try std.testing.expect(!p.accepts(&x, &x));
    try std.testing.expectError(error.PinCapacity, Packing.init(a, 2, 4, &messages, 8, 11));
}
test "balance moves whole intervals to equalize two rail directions" {
    const tasks = [_][]const usize{ &.{ 5, 2, 2, 1, 1 }, &.{ 5, 2, 2, 1, 1 }, &.{ 9, 6, 2, 1, 1 }, &.{ 1, 2, 0, 1, 1 } };
    var b = try balance(std.testing.allocator, &tasks, 2, 2, 5);
    defer b.deinit();
    var totals: [2][2]usize = @splat(@splat(0));
    for (tasks, b.factors) |row, i| for (0..2) |axis| {
        totals[i][axis] += row[axis + 1];
    };
    for (b.moves) |move| {
        totals[move.source][move.axis] -= move.count;
        totals[move.destination][move.axis] += move.count;
    }
    try std.testing.expectEqual(totals[0], totals[1]);
}
test "identity recovery keeps selector multiplicity and subtracts the second error" {
    const a = std.testing.allocator;
    var m = try Tensor(i128).fromSlice(a, &.{ 2, 2 }, &.{ 1, -1, 2, 3 });
    defer m.deinit();
    const term = Term{ .integer = m, .rails = &.{0}, .exponent = -1 };
    var f = try execute(a, 1, &.{ term, term }, false);
    defer f.deinit();
    var z = try execute(a, 1, &.{ term, term }, true);
    defer z.deinit();
    try std.testing.expectEqual(D.one, f.data[0]);
    var short = try f.clone(a);
    defer short.deinit();
    short.data[2] = try short.data[2].add(D.pow2(20));
    short.data[1] = try short.data[1].add(D.pow2(-19));
    var c = try z.sub(a, short);
    defer c.deinit();
    var result = try recover(a, 1, z, short, f, c);
    defer result.deinit();
    try std.testing.expectEqual(19, result.denominator_bits);
    try std.testing.expectEqual(D.pow2(20), result.components.data[2].high);
    try std.testing.expectEqual(D.pow2(-19), result.components.data[1].low);
    for (result.components.data, 0..) |v, i| try std.testing.expectEqual(if (i == 0 or i == 3) D.one else D.zero, try v.total());
    short.data[3] = D.one;
    c.data[3] = try z.data[3].sub(D.one);
    try std.testing.expectError(error.CompressionMismatch, recover(a, 1, z, short, f, c));
}

/// The two adjacent endpoint bits of each rail must agree.
fn isDiagonal(index: usize, rails: usize) bool {
    var x = index;
    for (0..rails) |_| {
        const pair = x & 3;
        if (pair == 1 or pair == 2) return false;
        x >>= 2;
    }
    return true;
}

fn wideDims(a: Allocator, e: usize) ![]usize {
    if (e >= @bitSizeOf(usize) / 2) return error.Overflow;
    const dims = try a.alloc(usize, 2 * e);
    @memset(dims, 2);
    return dims;
}

pub fn identityWide(a: Allocator, e: usize) !wide.Tensor {
    return executeWide(a, e, &.{}, true);
}

pub const WideTerm = struct {
    integer: wide.Tensor,
    exponent: i64,
    rails: []const usize,
};

pub fn executeWide(a: Allocator, e: usize, terms: []const WideTerm, add_identity: bool) !wide.Tensor {
    const dims = try wideDims(a, e);
    defer a.free(dims);
    var result = try wide.Tensor.init(a, dims);
    errdefer result.deinit();
    if (add_identity) {
        for (result.data, 0..) |*x, i| {
            if (isDiagonal(i, e)) try x.add(a, .{ .m = 1, .exp = 0 }, false);
        }
    }
    for (terms) |t| {
        if (!std.mem.eql(usize, dims, t.integer.dims)) return error.InvalidShape;
        try t.integer.validate();
        try layout.permutation(e, t.rails);
        for (result.data, 0..) |*v, i| {
            var src: usize = 0;
            for (t.rails) |j| src = src * 4 + ((i >> @intCast(2 * (e - 1 - j))) & 3);
            const value = t.integer.data[src];
            if (!value.divisible(0)) return error.NotIntegral;
            try v.appendShifted(a, value, t.exponent, false);
        }
    }
    return result;
}

pub const WideRecovery = struct {
    /// The supplied C is copied. All three tensors are independently owned.
    correction: wide.Tensor,
    high: wide.Tensor,
    low: wide.Tensor,
    denominator_bits: u64,

    pub fn deinit(r: *WideRecovery) void {
        r.correction.deinit();
        r.high.deinit();
        r.low.deinit();
        r.* = undefined;
    }
};

/// Equations (15.1) and (15.2) on arbitrary mantissas. Use centered
/// residues for the two precisions before subtracting their error pairs.
pub fn recoverWide(a: Allocator, e: usize, z: wide.Tensor, zhat: wide.Tensor, f: wide.Tensor, c: wide.Tensor) !WideRecovery {
    if (e == 0) return error.InvalidDimension;
    const dims = try wideDims(a, e);
    defer a.free(dims);
    for ([_]wide.Tensor{ z, zhat, f, c }) |t| {
        if (!std.mem.eql(usize, t.dims, dims)) return error.InvalidShape;
        try t.validate();
    }
    var high = try wide.Tensor.init(a, dims);
    errdefer high.deinit();
    var low = try wide.Tensor.init(a, dims);
    errdefer low.deinit();
    var denominator: u64 = 0;
    const bits: i64 = @intCast(e);
    for (z.data, zhat.data, f.data, c.data, 0..) |orig, short, plan, v, i| {
        var id = Sum{};
        defer id.deinit(a);
        if (isDiagonal(i, e)) try id.add(a, .{ .m = 1, .exp = 0 }, false);
        var delta = try orig.clone(a);
        defer delta.deinit(a);
        try delta.append(a, plan, true);
        if (!try delta.eql(a, id)) return error.IdentityMismatch;

        var first = try orig.clone(a);
        defer first.deinit(a);
        try first.append(a, short, true);
        try first.append(a, v, true);
        const l = &low.data[i];
        l.* = try first.residue(a, 100 * bits);
        if (!try l.small(a, 100 * bits)) return error.AccelerationMismatch;
        const h = &high.data[i];
        h.* = try first.clone(a);
        try h.append(a, l.*, true);

        var second = try plan.clone(a);
        defer second.deinit(a);
        try second.append(a, short, true);
        var l2 = try second.residue(a, 20 * bits);
        defer l2.deinit(a);
        if (!try l2.small(a, 19 * bits)) return error.CompressionMismatch;
        try second.append(a, l2, true);
        try h.append(a, second, true);
        try l.append(a, l2, true);
        if (!h.divisible(20 * bits) or !try l.small(a, 18 * bits)) return error.Inaccurate;

        var total = try v.clone(a);
        defer total.deinit(a);
        try total.append(a, h.*, false);
        try total.append(a, l.*, false);
        if (!try total.eql(a, id)) return error.RecoveryMismatch;
        if (v.valuation()) |k| {
            if (k < 0) denominator = @max(denominator, @abs(k));
        }
    }
    return .{ .correction = try c.clone(a), .high = high, .low = low, .denominator_bits = denominator };
}

test "wide rail recovery preserves both signed tails and detects wrong identity" {
    const a = std.testing.allocator;
    var unit = try identityWide(a, 2);
    defer unit.deinit();
    const term = WideTerm{ .integer = unit, .exponent = 1_000_000_000_000, .rails = &.{ 1, 0 } };
    var z = try executeWide(a, 2, &.{term}, true);
    defer z.deinit();
    var f = try executeWide(a, 2, &.{term}, false);
    defer f.deinit();
    var c = try unit.clone(a);
    defer c.deinit();
    var short = try f.clone(a);
    defer short.deinit();
    try short.data[1].add(a, .{ .m = 1, .exp = 1_000_000_000_000 }, false);
    try short.data[1].add(a, .{ .m = 1, .exp = -1_000_000_000_000 }, false);
    try c.data[1].add(a, .{ .m = 1, .exp = 40 }, true);
    try c.data[1].add(a, .{ .m = 1, .exp = -38 }, false);
    try std.testing.expectError(error.AccelerationMismatch, recoverWide(a, 2, z, short, f, c));
    try short.data[1].add(a, .{ .m = 1, .exp = 40 }, false);
    try short.data[1].add(a, .{ .m = 1, .exp = -38 }, true);
    var res = try recoverWide(a, 2, z, short, f, c);
    defer res.deinit();
    try std.testing.expectEqual(38, res.denominator_bits);
    try std.testing.expectEqual(-1, res.low.data[1].signum());
    try std.testing.expectEqual(40, res.high.data[1].valuation().?);
    try z.data[0].add(a, .{ .m = 1, .exp = -1_000_000_000_000 }, true);
    try std.testing.expectError(error.IdentityMismatch, recoverWide(a, 2, z, short, f, c));
    try f.data[1].add(a, .{ .m = 1, .exp = -1 }, false);
    try std.testing.expectError(error.NotIntegral, executeWide(a, 2, &.{.{ .integer = f, .exponent = 1, .rails = &.{ 0, 1 } }}, false));
}
