//! Finite repacking of XOR replicas, using one transformation for every
//! connected component. All choices and acceptance tests are integral.
const std = @import("std");
const math = std.math;
const energy = @import("energy.zig");
const Allocator = std.mem.Allocator;
pub const bias = @import("bias.zig");
const U = u256;
fn mul(x: U, y: U) !U {
    return math.mul(U, x, y);
}
fn add(x: U, y: U) !U {
    return math.add(U, x, y);
}

fn reduce(x0: usize, modulus: usize) usize {
    var x = x0;
    while (x >= 1 and @clz(x) <= @clz(modulus)) x ^= modulus << @intCast(@clz(modulus) - @clz(x));
    return x;
}
/// Multiplication on the high coordinates as a finite binary vector space.
const Binary = struct {
    size: usize,
    polynomial: usize,
    fn product(f: Binary, x: usize, y: usize) usize {
        var u = x;
        var v = y;
        var res: usize = 0;
        while (v != 0) : (v >>= 1) {
            if (v & 1 != 0) res ^= u;
            u <<= 1;
            if (u >= f.size) u ^= f.polynomial;
        }
        return res;
    }
    /// Test that X^(2^k) = X and gcd(X^(2^i)-X,p)=1 through floor(k/2).
    fn valid(f: Binary) bool {
        const x = reduce(2, f.polynomial);
        var t = x;
        const k: usize = @ctz(f.size);
        for (1..k + 1) |i| {
            t = f.product(t, t);
            if (2 * i <= k) {
                var u = f.polynomial;
                var v = t ^ x;
                while (v != 0) {
                    const r = reduce(u, v);
                    u = v;
                    v = r;
                }
                if (u != 1) return false;
            }
        }
        return t == x;
    }
    fn init(size: usize) !Binary {
        if (size < 2 or !math.isPowerOfTwo(size)) return error.InvalidDimension;
        var low: usize = 1;
        while (low < size) : (low += 2) {
            const f = Binary{ .size = size, .polynomial = size | low };
            if (f.valid()) return f;
        }
        return error.NoField;
    }
};

pub const Transform = struct {
    high: Binary,
    shear_field: Binary,
    low: usize,
    multiplier: usize,
    offset: usize,
    shear: usize,
    pub fn init(high: usize, low: usize, multiplier: usize, offset: usize, shear: usize) !Transform {
        if (low == 0 or !math.isPowerOfTwo(low) or multiplier == 0 or multiplier >= high or offset >= high or shear >= @max(high, low)) return error.InvalidParameter;
        _ = try math.mul(usize, high, low);
        return .{ .high = try Binary.init(high), .shear_field = try Binary.init(@max(high, low)), .low = low, .multiplier = multiplier, .offset = offset, .shear = shear };
    }
    /// (g,l) -> (A g + B, l + M g). The full shear family uses all
    /// multipliers in the larger field and has zero nontrivial bias.
    pub fn old(t: Transform, lane: usize) !usize {
        const g = lane / t.low;
        if (g >= t.high.size) return error.InvalidIndex;
        const hi = t.high.product(t.multiplier, g) ^ t.offset;
        const lo = lane % t.low ^ (t.shear_field.product(t.shear, g) & (t.low - 1));
        return hi * t.low + lo;
    }
    pub fn new(t: Transform, lane: usize) !usize {
        if (lane / t.low >= t.high.size) return error.InvalidIndex;
        var power = t.high.size - 2;
        var inv: usize = 1;
        var x = t.multiplier;
        while (power != 0) : (power >>= 1) {
            if (power & 1 == 1) inv = t.high.product(inv, x);
            x = t.high.product(x, x);
        }
        const g = t.high.product(inv, lane / t.low ^ t.offset);
        return g * t.low + (lane % t.low ^ (t.shear_field.product(t.shear, g) & (t.low - 1)));
    }
    pub fn displacement(t: Transform, old_shift: usize) !usize {
        return try t.new(old_shift) ^ try t.new(0);
    }
};

/// D and R from (10.5). The common shear list is built once per search.
pub const Parameters = struct {
    reference: u128,
    d: usize,
    r: usize,
    high: usize,
    /// Use the stronger simultaneous bounds from Repack.choice.
    tight: bool = false,
    pub fn exceptionFactor(p: Parameters) u8 {
        return if (p.tight) 2 else 4;
    }
    pub fn centeredFactor(p: Parameters) u8 {
        return if (p.tight) 4 else 8;
    }
};
pub const Report = struct { exceptional_count: usize, centered_times_h2: U, tested: usize, shear_count: usize = 0, shear_peak: usize = 0, relaxations: usize = 0 };
pub const Plan = struct {
    allocator: Allocator,
    group_sizes: []usize,
    exceptional: []bool,
    transform: Transform,
    report: Report,
    pub fn deinit(p: *Plan) void {
        p.allocator.free(p.group_sizes);
        p.allocator.free(p.exceptional);
        p.* = undefined;
    }
    pub fn groups(p: Plan) usize {
        const h = p.transform.high.size * p.transform.low;
        var count: usize = 0;
        for (p.group_sizes) |t| count += h / t;
        return count;
    }
    pub fn group(p: Plan, base: usize, old_lane: usize) !usize {
        if (base >= p.group_sizes.len) return error.InvalidIndex;
        const lane = try p.transform.new(old_lane);
        const lo = p.transform.low;
        var start: usize = 0;
        for (p.group_sizes[0..base]) |t| start += p.transform.high.size * lo / t;
        return start + (lane / lo / p.group_sizes[base]) * lo + lane % lo;
    }
    pub const Field = struct { src: usize, dst: usize, src_lane: usize, dst_lane: usize, width: usize, cut: bool };
    /// One record for every old field. Its two endpoints are tied to the
    /// same argument when cut. Within an arc the new source order is fixed.
    pub fn fields(p: Plan, a: Allocator, g: energy.Layout) ![]Field {
        if (g.bases != p.group_sizes.len or g.lanes != p.transform.high.size * p.transform.low) return error.InvalidShape;
        const out = try a.alloc(Field, try math.mul(usize, g.lanes, g.arcs.len));
        errdefer a.free(out);
        for (g.arcs, 0..) |arc, i| {
            if (arc.widths.len != g.lanes or arc.shift >= g.lanes or arc.from >= g.bases or arc.to >= g.bases) return error.InvalidArc;
            const shift = try p.transform.displacement(arc.shift);
            for (0..g.lanes) |j| {
                const src = try p.transform.old(j);
                const dst = try p.transform.old(j ^ shift);
                out[i * g.lanes + j] = .{ .src = try p.group(arc.from, src), .dst = try p.group(arc.to, dst), .src_lane = src, .dst_lane = dst, .width = arc.widths[src], .cut = p.exceptional[arc.from] or p.exceptional[arc.to] };
            }
        }
        return out;
    }
};

pub fn choose(a: Allocator, g: energy.Layout, base_load: usize, p: Parameters) !Plan {
    const degree = try g.degree();
    if (p.r < 2 or !math.isPowerOfTwo(p.r) or p.high < p.r or !math.isPowerOfTwo(p.high) or g.lanes < p.high or p.d == 0 or @as(u128, p.d) * p.d > p.r or p.reference == 0) return error.InvalidParameter;
    var l = try g.loads(a, base_load);
    defer l.deinit();
    const h = g.lanes;
    const low = h / p.high;
    const totals = try a.alloc(U, g.bases);
    defer a.free(totals);
    const sizes = try a.alloc(usize, g.bases);
    errdefer a.free(sizes);
    const exceptional = try a.alloc(bool, g.bases);
    errdefer a.free(exceptional);
    var sum: U = 0;
    var squares: U = 0;
    for (0..g.bases) |v| {
        var total: U = 0;
        for (l.at(v)) |w| {
            total += w;
            squares += @as(U, w) * w;
        }
        totals[v] = total;
        sum += total;
        if (total * g.bases > @as(U, p.d) * p.reference) return error.MeanTooHigh;
        sizes[v] = p.r;
        while (sizes[v] > 1 and total * g.bases * sizes[v] > @as(U, p.r) * p.reference) sizes[v] /= 2;
    }
    if (sum > p.reference) return error.LoadTooHigh;
    const dx = @as(U, p.d) * p.reference;
    if (try mul(squares, l.data.len) > try mul(dx, dx)) return error.RmsTooHigh;
    // ν_v is the maximum over graph distances. Since 4d is a power of
    // two, taking the binary floor commutes with the relaxation.
    var relaxations: usize = 0;
    var changed = true;
    while (changed) {
        changed = false;
        for (g.arcs) |arc| {
            for ([_]usize{ arc.from, arc.to }, [_]usize{ arc.to, arc.from }) |u, v| {
                const bound = @as(U, 4) * degree * sizes[u];
                if (sizes[v] > bound) {
                    sizes[v] = @intCast(bound);
                    relaxations += 1;
                    changed = true;
                }
            }
        }
    }
    var tr = try Transform.init(p.high, low, 1, 0, 0);
    const max_bad = p.exceptionFactor() * @as(U, g.bases) * p.d * p.d * p.r * p.r;
    const max_centered = try mul(try mul(p.centeredFactor() * @as(U, h), h), squares);
    const slices = try a.alloc(U, p.r);
    defer a.free(slices);
    var advice = try bias.Advice.init(a, if (low == 1) 1 else @max(low, p.high), p.r);
    defer advice.deinit();
    var tested: usize = 0;
    for (1..p.high) |alpha| for (0..p.high) |beta| {
        next: for (0..advice.count()) |index| {
            tr.multiplier = alpha;
            tr.offset = beta;
            tr.shear = try advice.get(index);
            tested = try math.add(usize, tested, 1);
            var bad: usize = 0;
            var centered: U = 0;
            for (0..g.bases) |v| {
                @memset(slices, 0);
                const t = sizes[v];
                const row = l.at(v);
                for (0..p.high / t) |group| for (0..low) |lo| {
                    var work: U = 0;
                    for (0..t) |j| {
                        const x = group * t + j;
                        const value = row[try tr.old(x * low + lo)];
                        slices[x % p.r] += value;
                        work += value;
                    }
                    const actual = work * h;
                    const expect = totals[v] * t;
                    const diff = @max(actual, expect) - @min(actual, expect);
                    centered = try add(centered, try mul(diff, diff));
                    if (centered > max_centered) continue :next;
                };
                exceptional[v] = false;
                for (slices) |ss| if ((ss * p.r -| totals[v]) * g.bases > p.reference) {
                    exceptional[v] = true;
                    bad += 1;
                    if (@as(U, bad) * p.high > max_bad) continue :next;
                    break;
                };
            }
            return .{ .allocator = a, .group_sizes = sizes, .exceptional = exceptional, .transform = tr, .report = .{ .exceptional_count = bad, .centered_times_h2 = centered, .tested = tested, .shear_count = advice.count(), .shear_peak = advice.peak, .relaxations = relaxations } };
        }
    };
    return error.NoTransform;
}

test "binary affine transformations preserve XOR translations and zero bias" {
    for ([_]usize{ 2, 4, 8, 16, 32 }) |high| {
        const low = 4;
        var t = try Transform.init(high, low, high - 1, high / 2, 1);
        for (0..high * low) |l| {
            const old = try t.old(l);
            try std.testing.expectEqual(l, try t.new(old));
            for (0..high * low) |shift| try std.testing.expectEqual(old ^ shift, try t.old(l ^ try t.displacement(shift)));
        }
        for (1..high) |g| for (1..low) |u| {
            var total: i32 = 0;
            for (0..@max(high, low)) |c| {
                t.shear = c;
                const v = try t.old(g * low) % low;
                if (@popCount(v & u) % 2 == 0) total += 1 else total -= 1;
            }
            try std.testing.expectEqual(0, total);
        };
    }
}
test "common deterministic choice and transport all fields including cut arguments" {
    const a = std.testing.allocator;
    const g: energy.Layout = .{ .bases = 3, .lanes = 8, .arcs = &.{ .{ .from = 0, .to = 1, .shift = 3, .widths = &.{ 30, 0, 0, 0, 0, 0, 0, 0 } }, .{ .from = 1, .to = 2, .shift = 2, .widths = &.{ 1, 1, 1, 1, 1, 1, 1, 1 } }, .{ .from = 2, .to = 0, .shift = 6, .widths = &.{ 1, 1, 1, 1, 1, 1, 1, 1 } } } };
    var p = try choose(a, g, 1, .{ .reference = 130, .d = 2, .r = 4, .high = 4 });
    defer p.deinit();
    try std.testing.expect(p.report.exceptional_count > 0);
    try std.testing.expect(p.groups() >= 6 and p.groups() <= 24);
    const fields = try p.fields(a, g);
    defer a.free(fields);
    var total: usize = 0;
    for (fields, 0..) |f, i| {
        const arc = g.arcs[i / 8];
        try std.testing.expectEqual(f.src_lane ^ arc.shift, f.dst_lane);
        try std.testing.expectEqual(arc.widths[f.src_lane], f.width);
        try std.testing.expect(f.src != f.dst);
        total += f.width;
    }
    try std.testing.expectEqual(46, total);
    try std.testing.expectError(error.MeanTooHigh, choose(a, g, 1, .{ .reference = 1, .d = 2, .r = 4, .high = 4 }));
}

test "a short shear list works for every nonzero high difference and low character" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]usize{ 2, 256 }) |low| {
        const high = 512 / low;
        var plan = try bias.Advice.init(a, 256, 2);
        defer plan.deinit();
        var tr = try Transform.init(high, low, 1, 0, 0);
        for (1..high) |g| for (1..low) |u| {
            var sum: i64 = 0;
            for (0..plan.count()) |i| {
                tr.shear = try plan.get(i);
                const y = try tr.old(g * low) % low;
                sum += if (@popCount(y & u) % 2 == 0) @as(i64, 1) else -1;
            }
            try t.expect(2 * @abs(sum) <= plan.count());
        };
        const w = [_]usize{1} ** 512;
        const graph = energy.Layout{ .bases = 2, .lanes = 512, .arcs = &.{
            .{ .from = 0, .to = 1, .shift = 17, .widths = &w }, .{ .from = 1, .to = 0, .shift = 59, .widths = &w },
        } };
        var chosen = try choose(a, graph, 1, .{ .reference = 3072, .r = 2, .d = 1, .high = high });
        defer chosen.deinit();
        try t.expectEqual(plan.count(), chosen.report.shear_count);
        try t.expectEqual(plan.peak, chosen.report.shear_peak);
        try t.expect(chosen.report.shear_count < 256);
        try t.expectEqual(1, chosen.report.tested);
    }
}

pub const Audit = struct {
    positions: usize,
    groups: usize,
    sum: U,
    squares: U,
    high: usize,
    low: usize,
};

/// Verify a returned plan by scanning in original lane order. Each size
/// reduction must be justified either by the load at this base or by
/// an incident arc that is tight in the final vector of group sizes.
/// The search ordinal refers to the generated advice list.
pub fn audit(a: Allocator, g: energy.Layout, base_load: usize, p: Parameters, plan: Plan) !Audit {
    const d = try g.degree();
    if (p.r < 2 or !math.isPowerOfTwo(p.r) or p.high < p.r or !math.isPowerOfTwo(p.high) or g.lanes < p.high or p.d == 0 or @as(u128, p.d) * p.d > p.r or p.reference == 0) return error.InvalidParameter;
    if (plan.group_sizes.len != g.bases or plan.exceptional.len != g.bases) return error.InvalidShape;
    var loads = try g.loads(a, base_load);
    defer loads.deinit();
    const tr = plan.transform;
    const low = g.lanes / p.high;
    if (!std.meta.eql(tr, try Transform.init(p.high, low, tr.multiplier, tr.offset, tr.shear))) return error.InvalidTransform;
    var list = try bias.Advice.init(a, if (low == 1) 1 else @max(p.high, low), p.r);
    defer list.deinit();
    const ordinal = plan.report.tested -| 1;
    if (plan.report.tested == 0 or plan.report.shear_count != list.count() or plan.report.shear_peak != list.peak or
        ordinal / list.count() / p.high + 1 != tr.multiplier or ordinal / list.count() % p.high != tr.offset or
        try list.get(ordinal % list.count()) != tr.shear) return error.InvalidOrdinal;
    if (plan.report.relaxations > g.bases * @as(usize, @ctz(p.r))) return error.InvalidGroup;
    const justified = try a.alloc(bool, g.bases);
    defer a.free(justified);
    @memset(justified, false);
    for (plan.group_sizes) |t| if (!math.isPowerOfTwo(t) or t > p.r) return error.InvalidGroup;
    for (g.arcs) |e| {
        for ([_]usize{ e.from, e.to }, [_]usize{ e.to, e.from }) |v, u| {
            const limit_ = @as(U, 4) * d * plan.group_sizes[u];
            if (plan.group_sizes[v] > limit_) return error.InvalidGroup;
            if (plan.group_sizes[v] == limit_) justified[v] = true;
        }
    }
    const stripes = try a.alloc(U, p.r);
    defer a.free(stripes);
    const grouped = try a.alloc(U, g.lanes);
    defer a.free(grouped);
    var sum: U = 0;
    var squares: U = 0;
    var deviations: U = 0;
    var exceptions: usize = 0;
    for (plan.group_sizes, 0..) |t, v| {
        const cur = grouped[0 .. g.lanes / t];
        @memset(cur, 0);
        @memset(stripes, 0);
        var total: U = 0;
        for (loads.at(v), 0..) |w, l| {
            const j = try tr.new(l);
            if (try tr.old(j) != l) return error.InvalidTransform;
            const h = j / low;
            stripes[h % p.r] += w;
            cur[h / t * low + j % low] += w;
            total += w;
            squares += @as(U, w) * w;
        }
        sum += total;
        if (total * g.bases > @as(U, p.d) * p.reference) return error.MeanTooHigh;
        const before = total * g.bases * t;
        const cap = @as(U, p.r) * p.reference;
        if (before > cap or (t < p.r and !justified[v] and 2 * before <= cap)) return error.InvalidGroup;
        var bad = false;
        for (stripes) |s| {
            if (g.bases * s * p.r > g.bases * total + p.reference) bad = true;
        }
        if (bad != plan.exceptional[v]) return error.InvalidException;
        exceptions += @intFromBool(bad);
        for (cur) |z| {
            const u = z * g.lanes;
            const y = total * t;
            const diff = @max(u, y) - @min(u, y);
            deviations = try add(deviations, try mul(diff, diff));
        }
    }
    const pos = loads.data.len;
    const groups = plan.groups();
    const scaled = @as(U, groups) * p.r;
    if (scaled < pos or scaled > 6 * @as(U, pos)) return error.InvalidGroup;
    if (sum > p.reference) return error.LoadTooHigh;
    const dx = @as(U, p.d) * p.reference;
    if (try mul(pos, squares) > try mul(dx, dx)) return error.RmsTooHigh;
    if (exceptions != plan.report.exceptional_count or @as(U, exceptions) * p.high > @as(U, p.exceptionFactor()) * g.bases * p.d * p.d * p.r * p.r) return error.InvalidException;
    const limit_ = try mul(@as(U, p.centeredFactor()) * g.lanes * g.lanes, squares);
    if (deviations != plan.report.centered_times_h2 or deviations > limit_) return error.InvalidDeviation;
    return .{ .positions = pos, .groups = groups, .sum = sum, .squares = squares, .high = p.high, .low = low };
}

test "recompute both simultaneous statistics and reject edited plans" {
    const t = std.testing;
    const a = t.allocator;
    const graph = energy.Layout{ .bases = 2, .lanes = 16, .arcs = &.{ .{ .from = 0, .to = 1, .shift = 3, .widths = &.{ 12, 8, 6, 3, 0, 1, 2, 3, 0, 0, 1, 2, 3, 0, 2, 1 } }, .{ .from = 1, .to = 0, .shift = 7, .widths = &.{ 1, 2, 0, 0, 1, 0, 1, 0, 5, 5, 0, 0, 4, 4, 1, 0 } } } };
    for ([_]usize{ 4, 8, 16 }) |hi| for ([_]bool{ false, true }) |strict| {
        const p = Parameters{ .reference = 200, .r = 4, .d = 2, .high = hi, .tight = strict };
        var plan = try choose(a, graph, 1, p);
        defer plan.deinit();
        const r = try audit(a, graph, 1, p, plan);
        try t.expectEqual(32, r.positions);
        try t.expectEqual(8, r.groups);
        plan.exceptional[0] = !plan.exceptional[0];
        try t.expectError(error.InvalidException, audit(a, graph, 1, p, plan));
        plan.exceptional[0] = !plan.exceptional[0];
        plan.report.centered_times_h2 += 1;
        try t.expectError(error.InvalidDeviation, audit(a, graph, 1, p, plan));
        plan.report.centered_times_h2 -= 1;
        plan.group_sizes[0] = 2;
        try t.expectError(error.InvalidGroup, audit(a, graph, 1, p, plan));
        plan.group_sizes[0] = 4;
        plan.report.tested += 1;
        try t.expectError(error.InvalidOrdinal, audit(a, graph, 1, p, plan));
    };
}

test "arc sweeps attain the same smoothed sizes from both directions" {
    const a = std.testing.allocator;
    const heavy = [_]usize{15} ** 64;
    const zero = [_]usize{0} ** 64;
    var edges: [32]energy.Arc = undefined;
    for (&edges, 0..) |*e, i| e.* = .{ .from = i, .to = (i + 1) % 32, .shift = i, .widths = if (i == 0) &heavy else &zero };
    const g = energy.Layout{ .lanes = 64, .bases = 32, .arcs = &edges };
    const p = Parameters{ .reference = 4096, .d = 8, .r = 64, .high = 64, .tight = true };
    for (0..2) |_| {
        var plan = try choose(a, g, 1, p);
        defer plan.deinit();
        const s = try audit(a, g, 1, p, plan);
        try std.testing.expectEqual(48, s.groups);
        try std.testing.expectEqual(2, plan.report.relaxations);
        try std.testing.expectEqual(0, plan.report.centered_times_h2);
        for (plan.group_sizes, 0..) |t, i| try std.testing.expectEqual(@as(usize, switch (i) {
            0, 1 => 8,
            2, 31 => 32,
            else => 64,
        }), t);
        std.mem.reverse(energy.Arc, &edges);
    }
}
