//! Corollary 5.11. Keep only reachable pairs of cumulative widths.
//! Every rejected low term retains the complete Z+G contribution at
//! positions without a low correction. Exponents are never materialized.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const template = @import("template.zig");
const Sum = @import("wide.zig").Sum;
pub const Entry = @import("template_search.zig").Entry;

pub const Factor = struct {
    width: u32,
    demand: i8,
    value: Entry,
};

pub const Cut = struct {
    low: u32,
    high: u32,
    /// Use the same floor for both cutoffs without converting α to f64.
    pub fn ratio(total: u32, numerator: u64, denominator: u64) !Cut {
        if (denominator == 0 or numerator > denominator) return error.InvalidParameter;
        const cap: u32 = @intCast(@as(u128, total) * numerator / denominator);
        return .{ .low = cap, .high = cap };
    }
};

pub const Plan = struct {
    /// Upper bound on the sum of the widths, called B in the paper.
    total: u32,
    low_rate: u32,
    high_rate: u32,
    extra: u32,
    cut: Cut,
    max_states: usize = 65536,

    pub const Bounds = struct {
        /// |discarded low| ≤ 2^low.
        low: i64,
        /// Discarded high is an integer multiple of 2^high.
        high: i64,
    };

    pub fn bounds(plan: Plan) !Bounds {
        if (plan.low_rate == 0 or plan.high_rate == 0 or plan.cut.low > plan.total or plan.cut.high > plan.total)
            return error.InvalidParameter;
        const lo = 2 * @as(i128, plan.total) - @as(i128, plan.low_rate) * (@as(i128, plan.cut.low) + 1);
        const hi = @as(i128, plan.high_rate) * (@as(i128, plan.cut.high) + 1) -
            (@as(i128, plan.low_rate) + plan.extra) * plan.total;
        return .{ .low = math.cast(i64, lo) orelse return error.Overflow, .high = math.cast(i64, hi) orelse return error.Overflow };
    }
    pub fn budget(plan: Plan, width: u32) template.Budget {
        return .{ .width = width, .low = plan.low_rate, .high = plan.high_rate, .extra = plan.extra, .selector_bits = 0 };
    }
};

pub const Product = struct {
    value: Entry,
    demand: i8,
    bounds: Plan.Bounds,
    peak_states: usize,

    pub fn deinit(p: *Product, a: A) void {
        p.value.deinit(a);
        p.* = undefined;
    }
    pub fn verify(p: Product, a: A) !void {
        if (!p.value.high.divisible(p.bounds.high)) return error.NotDivisible;
        if (!try p.value.low.atMostPower(a, p.bounds.low)) return error.Inaccurate;
        var diff = try p.value.total(a);
        defer diff.deinit(a);
        try diff.add(a, .{ .m = p.demand, .exp = 0 }, true);
        if (diff.signum() != 0) return error.IncorrectIdentity;
    }
};

const Position = struct { low: u128, high: u128 };
const States = std.AutoHashMapUnmanaged(Position, Sum);

fn clear(m: *States, a: A) void {
    var it = m.valueIterator();
    while (it.next()) |s| s.deinit(a);
    m.clearRetainingCapacity();
}

fn push(a: A, states: *States, key: Position, x: Sum, y: Sum, cap: usize) !void {
    if (x.signum() == 0 or y.signum() == 0) return;
    var p = try x.mul(a, y);
    defer p.deinit(a);
    if (states.getPtr(key)) |v| {
        try v.append(a, p, false);
        if (v.signum() == 0) {
            v.deinit(a);
            _ = states.remove(key);
        }
    } else {
        if (states.count() >= cap) return error.StateLimit;
        try states.put(a, key, p);
        p = .{};
    }
}

/// The caps count total width, not the number of chosen factors. The
/// extra bucket at each cutoff absorbs all larger values.
pub fn truncate(a: A, factors: []const Factor, plan: Plan) !Product {
    const limits = try plan.bounds();
    if (plan.max_states == 0) return error.StateLimit;
    var demand: i8 = 1;
    var mass: u32 = 0;
    for (factors) |f| {
        mass = try math.add(u32, mass, f.width);
        if (mass > plan.total) return error.WidthExceeded;
        try f.value.verify(a, f.demand, plan.budget(f.width));
        demand *= f.demand;
    }
    const terms = try expand(a, factors, plan.cut, plan.max_states);
    var out = Product{ .value = terms.value, .demand = demand, .bounds = limits, .peak_states = terms.peak_states };
    errdefer out.deinit(a);
    try out.verify(a);
    return out;
}

pub const Expansion = struct {
    value: Entry,
    peak_states: usize,

    pub fn deinit(out: *Expansion, a: A) void {
        out.value.deinit(a);
        out.* = undefined;
    }
};

/// Algebraic kernel shared with §8. The caller supplies the width
/// cutoffs and is responsible for the norm and divisibility estimates.
/// Each factor must sum to its demand, since the absorbed buckets use it.
pub fn expand(a: A, factors: []const Factor, cut: Cut, max_states: usize) !Expansion {
    return expandWith(a, factors, cut.low, cut.high, max_states);
}

pub const Weighted = struct { width: u128, demand: i8, value: Entry };

pub fn weighted(a: A, factors: []const Weighted, cap: u128, max_states: usize) !Expansion {
    if (cap == math.maxInt(u128)) return error.Overflow;
    return expandWith(a, factors, cap, cap, max_states);
}

fn expandWith(a: A, factors: anytype, low: u128, high: u128, max_states: usize) !Expansion {
    if (max_states == 0) return error.StateLimit;
    for (factors) |f| {
        var diff = try f.value.total(a);
        defer diff.deinit(a);
        try diff.add(a, .{ .m = f.demand, .exp = 0 }, true);
        if (diff.signum() != 0) return error.IncorrectIdentity;
    }
    var prev: States = .empty;
    defer {
        clear(&prev, a);
        prev.deinit(a);
    }
    var next: States = .empty;
    defer {
        clear(&next, a);
        next.deinit(a);
    }
    const zero = Position{ .low = 0, .high = 0 };
    try prev.put(a, zero, .{});
    try prev.getPtr(zero).?.add(a, .{ .m = 1, .exp = 0 }, false);
    var peak: usize = 1;
    const lost = Position{ .low = low + 1, .high = 0 };
    const high_bin = high + 1;
    for (factors) |f| {
        var total = try Sum.fromInt(a, f.demand);
        defer total.deinit(a);
        var both = try total.clone(a);
        defer both.deinit(a);
        try both.append(a, f.value.low, true);
        var it = prev.iterator();
        while (it.next()) |item| {
            const k = item.key_ptr.*;
            const v = item.value_ptr.*;
            if (k.low == lost.low) {
                try push(a, &next, lost, v, total, max_states);
                continue;
            }
            const lo = k.low +| f.width;
            const add_low = if (lo >= lost.low) lost else Position{ .low = lo, .high = k.high };
            try push(a, &next, add_low, v, f.value.low, max_states);
            if (k.high == high_bin) {
                try push(a, &next, k, v, both, max_states);
            } else {
                try push(a, &next, k, v, f.value.z, max_states);
                try push(a, &next, .{ .low = k.low, .high = @min(high_bin, k.high +| f.width) }, v, f.value.high, max_states);
            }
        }
        peak = @max(peak, next.count());
        clear(&prev, a);
        std.mem.swap(States, &prev, &next);
    }
    var out = Expansion{ .value = .{}, .peak_states = peak };
    errdefer out.deinit(a);
    var it = prev.iterator();
    while (it.next()) |item| {
        const k = item.key_ptr.*;
        const slot = if (k.low == lost.low) &out.value.low else if (k.high == high_bin) &out.value.high else &out.value.z;
        try slot.append(a, item.value_ptr.*, false);
    }
    return out;
}

fn triple(a: A, exp: i64, shift: i64) !Entry {
    var t = Entry{};
    errdefer t.deinit(a);
    try t.z.add(a, .{ .m = 1, .exp = 0 }, false);
    try t.high.add(a, .{ .m = 1, .exp = exp }, false);
    try t.low.add(a, .{ .m = 1, .exp = shift }, false);
    try t.z.append(a, t.high, true);
    try t.z.append(a, t.low, true);
    return t;
}

fn huge(a: A) !void {
    var t = try triple(a, 10000000, -1000000);
    defer t.deinit(a);
    const factors = [_]Factor{.{ .width = 1, .demand = 1, .value = t }} ** 3;
    const plan = Plan{ .total = 3, .low_rate = 1000000, .high_rate = 10000000, .extra = 10, .cut = try Cut.ratio(3, 1, 2) };
    var out = try truncate(a, &factors, plan);
    defer out.deinit(a);
    try std.testing.expectEqual(-1999994, out.bounds.low);
    try std.testing.expectEqual(16999970, out.bounds.high);
    try std.testing.expect(out.peak_states <= 7);
    try std.testing.expect(out.value.low.signum() != 0 and out.value.high.signum() != 0);
    // For three equal factors the exact low tail is 3l² - 2l³.
    var want = try Sum.fromAtom(a, .{ .m = 3, .exp = -2000000 });
    defer want.deinit(a);
    try want.add(a, .{ .m = -2, .exp = -3000000 }, false);
    try std.testing.expect(try want.eql(a, out.value.low));
}

test "sparse batch keeps a million-bit low correction independent of ten-million-bit high terms" {
    try huge(std.testing.allocator);
}

test "independent cutoffs agree with dense reference for every integer window" {
    const a = std.testing.allocator;
    const mod = @import("modular.zig");
    const D = @import("algebra.zig").Dyadic;
    var t = try triple(a, 8, -6);
    defer t.deinit(a);
    const factors = [_]Factor{ .{ .width = 1, .demand = 1, .value = t }, .{ .width = 2, .demand = 1, .value = t } };
    const v = mod.Triple{ .z = try t.z.toDyadic(), .high = D.pow2(8), .low = D.pow2(-6) };
    const dense = [_]mod.Factor{ .{ .width = 1, .entry = v }, .{ .width = 2, .entry = v } };
    var plan = Plan{ .total = 3, .low_rate = 3, .high_rate = 4, .extra = 4, .cut = undefined };
    for (0..4) |i| for (0..4) |j| {
        plan.cut = .{ .low = @intCast(i), .high = @intCast(j) };
        var out = try truncate(a, &factors, plan);
        defer out.deinit(a);
        const ref = try mod.truncateProduct(a, &dense, i, j);
        try std.testing.expect((try out.value.z.toDyadic()).eql(ref.z));
        try std.testing.expect((try out.value.high.toDyadic()).eql(ref.high));
        try std.testing.expect((try out.value.low.toDyadic()).eql(ref.low));
    };
    plan.max_states = 1;
    try std.testing.expectError(error.StateLimit, truncate(a, &factors, plan));
    plan.max_states = 50;
    plan.total = 2;
    plan.cut = try Cut.ratio(2, 1, 2);
    try std.testing.expectError(error.WidthExceeded, truncate(a, &factors, plan));
    plan.total = 3;
    plan.low_rate = 4;
    try std.testing.expectError(error.Inaccurate, truncate(a, &factors, plan));
}
