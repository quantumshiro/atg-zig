//! Axially ordered splicing into the original rails (§14). Coordinates
//! are stored in half units. Transverse excess has a rational upper
//! bound, so a floating-point norm cannot create a spurious saving.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const Grid = @import("descent.zig").Grid;
const Q = @import("algebra.zig").Rational;
const routing = @import("routing.zig");

pub const Event = struct {
    rail: usize,
    cell: usize,
    position2: i128,
    /// Null marks the two old pins. Their bits remain independent.
    pair: ?usize,

    fn before(x: Event, y: Event) bool {
        return x.rail < y.rail or (x.rail == y.rail and x.position2 < y.position2);
    }
    fn left2(x: Event) i128 {
        return x.position2 - @as(i128, if (x.pair != null) 2 else 0);
    }
    fn right2(x: Event) i128 {
        return x.position2 + @as(i128, if (x.pair != null) 2 else 0);
    }
};

fn center2(side: usize, coordinate: usize) i128 {
    return 3 * (2 * @as(i128, coordinate) + 1 - side);
}

pub const Ends = [2]u1;
pub const Extension = struct {
    allocator: A,
    old: []Ends,
    catalyst: []Ends,

    pub fn deinit(x: *Extension) void {
        x.allocator.free(x.old);
        x.allocator.free(x.catalyst);
        x.* = undefined;
    }
};

pub const Price = struct {
    scale: i128,
    projected: Q,
    excess_upper: Q,
    connecting_upper: Q,
    /// Hypothesis on the joint §13 factors.
    substituted_upper: Q,
    unit_upper: Q,
    delta: Q,
};

pub const Plan = struct {
    allocator: A,
    grid: Grid,
    copies: usize,
    rails: usize,
    pairs: usize,
    events: []Event,
    offsets: []usize,

    /// The same grid is repeated with disjoint rail and port labels.
    pub fn init(a: A, grid: Grid, copies: usize) !Plan {
        if (copies == 0) return error.InvalidDimension;
        const chunk = try grid.cells();
        const cells = try math.mul(usize, chunk, copies);
        const lanes = try math.mul(usize, cells, grid.axes);
        const rails = try math.mul(usize, lanes, grid.rails);
        const pairs = try math.mul(usize, lanes, grid.requests);
        const events = try a.alloc(Event, try math.add(usize, rails, pairs));
        errdefer a.free(events);
        const offsets = try a.alloc(usize, try math.add(usize, rails, 1));
        errdefer a.free(offsets);
        for (0..cells) |cell| {
            const local = cell % chunk;
            var stride: usize = 1;
            for (0..grid.axes) |axis| {
                const x = center2(grid.side, local / stride % grid.side);
                stride *= grid.side;
                const lane = cell * grid.axes + axis;
                for (0..grid.rails) |i| {
                    const rail = lane * grid.rails + i;
                    events[rail] = .{ .rail = rail, .cell = cell, .position2 = x, .pair = null };
                }
                for (0..grid.requests) |i| {
                    const picked = try grid.select(local, axis, i);
                    const owner = cell - local + picked.owner;
                    const rail = (owner * grid.axes + axis) * grid.rails + picked.index;
                    const pair = lane * grid.requests + i;
                    events[rails + pair] = .{ .rail = rail, .cell = cell, .position2 = x, .pair = pair };
                }
            }
        }
        try routing.sort(Event, a, events, Event.before);
        var at: usize = 0;
        for (0..rails) |id| {
            offsets[id] = at;
            while (at < events.len and events[at].rail == id) : (at += 1) {}
        }
        offsets[rails] = at;
        return .{ .allocator = a, .grid = grid, .copies = copies, .rails = rails, .pairs = pairs, .events = events, .offsets = offsets };
    }

    pub fn deinit(p: *Plan) void {
        p.allocator.free(p.events);
        p.allocator.free(p.offsets);
        p.* = undefined;
    }

    pub fn verify(p: Plan, a: A) !void {
        var q = try Plan.init(a, p.grid, p.copies);
        defer q.deinit();
        if (p.rails != q.rails or p.pairs != q.pairs or p.events.len != q.events.len or
            !std.mem.eql(usize, p.offsets, q.offsets)) return error.InvalidSplice;
        for (p.events, q.events) |x, y| if (!std.meta.eql(x, y)) return error.InvalidSplice;
    }

    pub fn along(p: Plan, rail: usize) ![]const Event {
        if (rail >= p.rails or p.offsets.len <= p.rails) return error.InvalidIndex;
        const first = p.offsets[rail];
        const last = p.offsets[rail + 1];
        if (first >= last or last > p.events.len) return error.InvalidSplice;
        return p.events[first..last];
    }

    pub fn extend(p: Plan, a: A, outer: []const Ends) !Extension {
        if (outer.len != p.rails) return error.InvalidShape;
        try p.verify(a);
        const old = try a.dupe(Ends, outer);
        errdefer a.free(old);
        const pairs = try a.alloc(Ends, p.pairs);
        errdefer a.free(pairs);
        for (outer, 0..) |ends, rail| {
            var side: u1 = 0;
            for (try p.along(rail)) |x| {
                if (x.pair) |j| pairs[j] = @splat(ends[side]) else side = 1;
            }
        }
        return .{ .allocator = a, .old = old, .catalyst = pairs };
    }

    /// Check every cable, including both exterior segments. During
    /// substitution the catalyst factors may replace the identities.
    pub fn accepts(p: Plan, outer: []const Ends, old: []const Ends, pairs: []const Ends, identities: bool) !bool {
        if (outer.len != p.rails or old.len != p.rails or pairs.len != p.pairs) return error.InvalidShape;
        for (outer, old, 0..) |ends, pins, rail| {
            var last = ends[0];
            var seen = false;
            for (try p.along(rail)) |x| {
                if (x.rail != rail) return error.InvalidSplice;
                const next = if (x.pair) |j| blk: {
                    if (j >= pairs.len) return error.InvalidSplice;
                    if (identities and pairs[j][0] != pairs[j][1]) return false;
                    break :blk pairs[j];
                } else blk: {
                    if (seen) return error.InvalidSplice;
                    seen = true;
                    break :blk pins;
                };
                if (last != next[0]) return false;
                last = next[1];
            }
            if (!seen) return error.InvalidSplice;
            if (last != ends[1]) return false;
        }
        return true;
    }

    /// Sum the exact axial lengths. At each end dx ≥ L/2, so
    /// sqrt(dx²+t²)-dx ≤ t²/L. Deduct every length-two segment once.
    pub fn price(p: Plan, a: A, scale0: usize, volume: u128, M: Q) !Price {
        if (scale0 < 3 or M.num <= 0 or M.den <= 0 or volume == 0) return error.InvalidParameter;
        try p.verify(a);
        const L = try math.mul(i128, scale0, p.grid.side);
        const twice = try math.mul(i128, 2, L);
        var length2: i256 = 0;
        var off4: i256 = 0;
        for (0..p.rails) |r| {
            const line = try p.along(r);
            const axis = (r / p.grid.rails) % p.grid.axes;
            var owner = (r / p.grid.rails) / p.grid.axes;
            for (0..p.grid.axes) |j| {
                const x: i256 = center2(p.grid.side, owner % p.grid.side);
                if (j != axis) off4 += x * x;
                owner /= p.grid.side;
            }
            var previous: i256 = -twice;
            for (line) |x| {
                if (x.left2() < previous) return error.UnorderedCable;
                length2 += x.left2() - previous;
                previous = x.right2();
            }
            length2 += twice - previous;
            if (@as(i256, twice) + line[0].left2() < L or twice - previous < L)
                return error.UnorderedCable;
        }
        const projected = Q.int(math.cast(i128, @divExact(length2, 2)) orelse return error.Overflow);
        if (projected.num != @as(i256, twice) * p.rails - 2 * @as(i256, p.pairs)) return error.InvalidSplice;
        const excess = try Q.init(math.cast(i128, off4) orelse return error.Overflow, twice);
        const connecting = try projected.add(excess);
        const deficit = try Q.int(math.cast(i128, volume) orelse return error.Overflow).div(try M.mul(Q.int(2)));
        const cost = try Q.int(2 * @as(i128, p.pairs)).sub(deficit);
        const total = try (try connecting.add(cost)).div(Q.int(L));
        const delta = try Q.int(2).sub(try total.div(Q.int(p.rails)));
        if (delta.num <= 0) return error.NoStrictSaving;
        return .{ .scale = L, .projected = projected, .excess_upper = excess, .connecting_upper = connecting, .substituted_upper = cost, .unit_upper = total, .delta = delta };
    }
};

test "axial reuse preserves the two old bits and every catalyst has one legal continuation" {
    const t = std.testing;
    const a = t.allocator;
    var p = try Plan.init(a, .{ .side = 4, .axes = 1, .rails = 1, .requests = 3 }, 2);
    defer p.deinit();
    const bits = [_]Ends{ .{ 0, 1 }, .{ 1, 0 }, .{ 1, 1 }, .{ 0, 0 } } ** 2;
    for (0..8) |i| try t.expectEqual(4, (try p.along(i)).len);
    var ext = try p.extend(a, &bits);
    defer ext.deinit();
    try t.expect(try p.accepts(&bits, ext.old, ext.catalyst, true));
    for (ext.catalyst) |*pair| {
        pair.*[0] ^= 1;
        try t.expect(!try p.accepts(&bits, ext.old, ext.catalyst, true));
        pair.*[0] ^= 1;
    }
    const cost = try p.price(a, 10, 80, Q.int(2));
    try t.expect(cost.excess_upper.eql(.zero));
    try t.expect(cost.projected.eql(Q.int(592)));
    try t.expect(cost.delta.eql(try Q.init(1, 16)));
    p.events[1].cell ^= 1;
    try t.expectError(error.InvalidSplice, p.verify(a));
}

test "rational transverse excess gives a checked unit-frame rebate" {
    const t = std.testing;
    const a = t.allocator;
    var p = try Plan.init(a, .{ .side = 2, .axes = 2, .rails = 1, .requests = 1 }, 1);
    defer p.deinit();
    const q = try p.price(a, 100, 16, Q.int(2));
    try t.expect(q.excess_upper.eql(try Q.init(9, 50)));
    try t.expect(q.unit_upper.order(Q.int(16)) == .lt);
    try t.expectError(error.NoStrictSaving, p.price(a, 3, 16, Q.int(2)));
}
