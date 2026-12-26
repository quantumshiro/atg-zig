//! Theorem 6.1. Integer profiles for finite shared-label products.
//! Tables use subset masks. Bit i denotes terminal i.
const std = @import("std");
const Q = @import("algebra.zig").Rational;
const shared = @import("shared.zig");
const Sum = @import("wide.zig").Sum;
const A = std.mem.Allocator;
const math = std.math;

fn count(sites: usize) !usize {
    if (sites == 0 or sites >= @bitSizeOf(usize)) return error.InvalidDimension;
    return @as(usize, 1) << @intCast(sites);
}

fn mask(label: shared.Label) usize {
    var m: usize = 0;
    for (label.sites) |i| m |= @as(usize, 1) << @intCast(i);
    return m;
}

fn valid(q: Q) !void {
    if (q.den <= 0 or !(try Q.init(q.num, q.den)).eql(q)) return error.InvalidRational;
}
fn ceil(q: Q) !u128 {
    if (q.num < 0) return error.InvalidParameter;
    return @intCast(try math.divCeil(i128, q.num, q.den));
}

/// Exact widths for points on the line. Distinct terminals are required.
pub fn line(a: A, points: []const Q) ![]Q {
    const len = try count(points.len);
    for (points, 0..) |x, i| {
        try valid(x);
        for (points[0..i]) |y| if (x.eql(y)) return error.RepeatedSite;
    }
    const w = try a.alloc(Q, len);
    errdefer a.free(w);
    w[0] = Q.zero;
    for (1..len) |m| {
        var lo = points[@ctz(m)];
        var hi = lo;
        var subset = m;
        while (subset != 0) : (subset &= subset - 1) {
            const x = points[@ctz(subset)];
            if (lo.order(x) == .gt) lo = x;
            if (hi.order(x) == .lt) hi = x;
        }
        w[m] = try hi.sub(lo);
    }
    return w;
}

fn validate(w: []const Q) !usize {
    if (w.len < 2 or !math.isPowerOfTwo(w.len)) return error.InvalidShape;
    for (w, 0..) |v, m| {
        try valid(v);
        if (v.num < 0 or (v.num == 0) != (@popCount(m) < 2)) return error.InvalidWidth;
        var subset = m;
        while (subset != 0) : (subset &= subset - 1) {
            const prev = m ^ (subset & -%subset);
            if (w[prev].order(v) == .gt) return error.InvalidWidth;
        }
    }
    return @ctz(w.len);
}

/// Sufficient block scale for the rounding step. This is independent of
/// the nonconstructive threshold for the quality of an approximant.
pub fn blockSize(width: []const Q, epsilon: Q) !u64 {
    const sites = try validate(width);
    try valid(epsilon);
    if (epsilon.num <= 0) return error.InvalidParameter;
    var loss = try width[width.len - 1].mul(Q.int(2 + sites));
    for (width) |w| loss = try loss.add(w);
    return math.cast(u64, @max(1, try ceil(try loss.div(epsilon)))) orelse error.Overflow;
}

/// Compute floor(log₂ ∏ dim) after grouping all labels with the same
/// endpoint set. Neither the alphabet cardinalities nor their product
/// need to fit in a shared machine word.
pub fn capacities(a: A, t: shared.Target) ![]u64 {
    try t.validate();
    const len = try count(t.sites);
    const v = try a.alloc(Sum, len);
    defer a.free(v);
    @memset(v, .{});
    defer for (v) |*x| x.deinit(a);
    for (t.labels) |l| {
        const x = &v[mask(l)];
        var factor = try Sum.fromInt(a, l.dim);
        defer factor.deinit(a);
        const next = if (x.digits.items.len == 0) try factor.clone(a) else try x.mul(a, factor);
        x.deinit(a);
        x.* = next;
    }
    const out = try a.alloc(u64, len);
    for (out, v) |*n, x| n.* = @intCast(x.logFloor() orelse 0);
    return out;
}

pub const Request = struct {
    scale: u64,
    block: u64,
    cost: Q,
    /// null for absolute error only. Otherwise h in log₂(2+h).
    denominator: ?u64 = null,

    pub fn copies(r: Request) !u64 {
        if (r.block == 0 or r.scale < r.block) return error.InvalidScale;
        return r.scale / r.block;
    }
    pub fn selector(r: Request) !u8 {
        const n = try r.copies();
        const h = r.denominator orelse return 0;
        const z: u128 = @as(u128, h) + 1;
        const log: u64 = 128 - @as(u64, @clz(z));
        return @intCast(try math.divCeil(u64, log, n));
    }
};

pub const Arm = struct {
    demand: u64,
    supply: u128,
};

pub const Profile = struct {
    a: A,
    arms: []Arm,
    copies: u64,
    selector: u8,
    target_price: Q,
    /// Bound for the direct sum on the selected Euclidean price,
    /// including the full terminal tag and the denominator selector.
    price_bound: Q,

    pub fn deinit(p: *Profile) void {
        p.a.free(p.arms);
        p.* = undefined;
    }

    pub fn expensive(p: Profile) bool {
        return p.target_price.order(p.price_bound) == .gt;
    }

    /// Convert binary letters into the original mixed-radix digits at
    /// one terminal. Concatenate copies most significant bit first.
    /// Unused masks and labels at other terminals are ignored.
    pub fn pull(p: Profile, t: shared.Target, site: usize, words: []const []const u1, digits: []usize) !void {
        try t.validate();
        if (try count(t.sites) != p.arms.len or words.len != p.arms.len or
            digits.len != t.labels.len or site >= t.sites) return error.InvalidShape;
        @memset(digits, 0);
        for (p.arms, words, 0..) |arm, word, m| {
            if (m & (@as(usize, 1) << @intCast(site)) == 0) continue;
            if (try math.mul(u64, arm.demand, p.copies) != word.len) return error.InvalidWord;
            for (word) |bit| {
                var carry: u128 = bit;
                var j = t.labels.len;
                while (j != 0) {
                    j -= 1;
                    const l = t.labels[j];
                    if (mask(l) != m) continue;
                    const d: u128 = 2 * @as(u128, digits[j]) + carry;
                    digits[j] = @intCast(d % l.dim);
                    carry = d / l.dim;
                }
                if (carry != 0) return error.InvalidWord;
            }
        }
    }
};

pub fn plan(a: A, width: []const Q, payload: []const u64, request: Request) !Profile {
    const sites = try validate(width);
    if (payload.len != width.len or payload[0] != 0) return error.InvalidShape;
    const n = try request.copies();
    try valid(request.cost);
    if (request.cost.num < 0) return error.InvalidParameter;
    const per = try request.cost.div(Q.int(n));
    const selector = try request.selector();
    const arms = try a.alloc(Arm, width.len);
    errdefer a.free(arms);
    var price = Q.zero;
    for (arms, width, payload) |*arm, w, b| {
        arm.* = .{
            .demand = b / n,
            .supply = if (w.num == 0) 0 else try ceil(try per.div(w)),
        };
        price = try price.add(try w.mul(Q.int(arm.demand)));
    }
    const extra = try width[width.len - 1].mul(Q.int(1 + sites + selector));
    return .{ .a = a, .arms = arms, .copies = n, .selector = selector, .target_price = price, .price_bound = try per.add(extra) };
}

/// The maximizing subset in the distortion test. Ordinary widths are
/// supplied by a caller. This check alone cannot certify a spectral point.
pub fn distortion(width: []const Q, ordinary: []const Q) !struct { subset: usize, ratio: Q } {
    const sites = try validate(width);
    if (sites < 2 or width.len != ordinary.len or !ordinary[ordinary.len - 1].eql(Q.one))
        return error.InvalidProfile;
    var best = Q.zero;
    var idx: usize = 0;
    for (width, ordinary, 0..) |w, v, m| {
        try valid(v);
        if (v.num < 0 or v.order(Q.one) == .gt or (w.num == 0 and v.num != 0)) return error.InvalidProfile;
        if (w.num == 0) continue;
        const r = try v.div(w);
        if (r.order(best) == .gt) {
            best = r;
            idx = m;
        }
    }
    return .{ .subset = idx, .ratio = best };
}

test "mixed radices are combined before rounding and restrictions recover the Kronecker delta" {
    const a = std.testing.allocator;
    const t = shared.Target{ .sites = 2, .labels = &.{
        .{ .sites = &.{ 0, 1 }, .dim = 3 },
        .{ .sites = &.{ 1, 0 }, .dim = 3 },
        .{ .sites = &.{0}, .dim = 2 },
    } };
    const payload = try capacities(a, t);
    defer a.free(payload);
    try std.testing.expectEqualSlices(u64, &.{ 0, 1, 0, 3 }, payload);
    const w = try line(a, &.{ Q.int(-1), Q.int(1) });
    defer a.free(w);
    var prof = try plan(a, w, payload, .{ .scale = 9, .block = 8, .cost = Q.one });
    defer prof.deinit();
    try std.testing.expectEqual(3, prof.arms[3].demand);
    try std.testing.expectEqual(1, prof.arms[3].supply);
    try std.testing.expectEqual(1, prof.copies);
    var local: [8]usize = undefined;
    for (0..8) |i| {
        var digits: [3]usize = undefined;
        const word = [_]u1{ @truncate(i >> 2), @truncate(i >> 1), @truncate(i) };
        const words = [_][]const u1{ &.{}, &.{1}, &.{}, &word };
        try prof.pull(t, 0, &words, &digits);
        const u = 3 * digits[0] + digits[1];
        try std.testing.expectEqual(i, u);
        try std.testing.expectEqual(1, digits[2]);
        local[i] = u * 2 + digits[2];
        try prof.pull(t, 1, &words, &digits);
        try std.testing.expectEqual(i, 3 * digits[0] + digits[1]);
        try std.testing.expectEqual(0, digits[2]);
    }
    for (local, 0..) |v, i| for (0..8) |j| {
        try std.testing.expectEqual(@intFromBool(i == j), try t.entry(a, &.{ v, j }));
    };
}

test "non-Euclidean price test, selector and loss per block" {
    const a = std.testing.allocator;
    const w = try line(a, &.{ Q.int(0), Q.int(2), Q.int(5) });
    defer a.free(w);
    const half = try Q.init(1, 2);
    const cost = try Q.init(81, 2);
    const H = try blockSize(w, half);
    try std.testing.expectEqual(80, H);
    var p = try plan(a, w, &.{ 0, 0, 0, 160, 0, 2, 7, 56 }, .{
        .scale = 350,
        .block = H,
        .cost = cost,
        .denominator = 255,
    });
    defer p.deinit();
    try std.testing.expectEqual(4, p.copies);
    try std.testing.expectEqual(3, p.selector);
    try std.testing.expectEqual(6, p.arms[3].supply);
    try std.testing.expectEqual(3, p.arms[5].supply);
    try std.testing.expectEqual(4, p.arms[6].supply);
    try std.testing.expectEqual(3, p.arms[7].supply);
    try std.testing.expectEqual(14, p.arms[7].demand);
    try std.testing.expectEqual(Q.int(153), p.target_price);
    try std.testing.expectEqual(try Q.init(361, 8), p.price_bound);
    try std.testing.expect(p.expensive());
    const price = [_]Q{ Q.zero, Q.zero, Q.zero, half, Q.zero, Q.one, half, Q.one };
    const hit = try distortion(w, &price);
    try std.testing.expectEqual(3, hit.subset);
    try std.testing.expectEqual(try Q.init(1, 4), hit.ratio);
    const lhs = try hit.ratio.mul(cost);
    const rhs = try price[hit.subset].mul(Q.int(@intCast(p.copies * p.arms[hit.subset].supply)));
    try std.testing.expect(lhs.order(rhs) != .gt);
}

test "large alphabets, endpoint order, exact boundary for denominator" {
    const a = std.testing.allocator;
    const labels = [_]shared.Label{.{ .sites = &.{ 0, 1 }, .dim = 3 }} ** 300;
    const payload = try capacities(a, .{ .sites = 2, .labels = &labels });
    defer a.free(payload);
    try std.testing.expectEqual(475, payload[3]);
    var req = Request{ .scale = 12, .block = 3, .cost = Q.int(0) };
    try std.testing.expectEqual(0, try req.selector());
    req.denominator = 0;
    try std.testing.expectEqual(1, try req.selector());
    req.denominator = 254;
    try std.testing.expectEqual(2, try req.selector());
    req.denominator = 255;
    try std.testing.expectEqual(3, try req.selector());
    req.denominator = math.maxInt(u64);
    try std.testing.expectEqual(17, try req.selector());
}

test "reject invalid scales, inconsistent widths and too many letters" {
    const a = std.testing.allocator;
    const w = [_]Q{ Q.zero, Q.zero, Q.zero, Q.one };
    try std.testing.expectError(error.InvalidWidth, blockSize(&.{ Q.zero, Q.one }, Q.one));
    try std.testing.expectError(error.RepeatedSite, line(a, &.{ Q.one, Q.one }));
    try std.testing.expectError(error.InvalidScale, plan(a, &w, &.{ 0, 0, 0, 1 }, .{ .scale = 1, .block = 2, .cost = Q.zero }));
    try std.testing.expectError(error.InvalidParameter, blockSize(&w, Q.zero));
    try std.testing.expectError(error.InvalidProfile, distortion(&w, &.{ Q.zero, Q.zero, Q.zero, Q.zero }));
    var p = try plan(a, &w, &.{ 0, 0, 0, 2 }, .{ .scale = 2, .block = 2, .cost = Q.zero });
    defer p.deinit();
    var digits: [1]usize = undefined;
    const t = shared.Target{ .sites = 2, .labels = &.{.{ .sites = &.{ 0, 1 }, .dim = 3 }} };
    try std.testing.expectError(error.InvalidWord, p.pull(t, 0, &.{ &.{}, &.{}, &.{}, &.{ 1, 1 } }, &digits));
    try std.testing.expectError(error.InvalidWord, p.pull(t, 0, &.{ &.{}, &.{}, &.{}, &.{0} }, &digits));
}
