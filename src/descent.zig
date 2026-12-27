//! Finite scheduling, volume bookkeeping, and catalyst splicing (§§13–14).
//! Asymptotic constants such as W, b₀ and d are supplied by the caller.
pub const clock = @import("stage_descent_schedule.zig");
pub const rates = @import("stage_descent_rate.zig");
pub const distribution = @import("stage_descent_cells.zig");
pub const splice = @import("stage_descent_splice.zig");
pub const lanes = @import("stage_descent_lanes.zig");
pub const ledger = @import("stage_descent_ledger.zig");
pub const cost = @import("stage_descent_cost.zig");
pub const change = @import("stage_descent_change.zig");
pub const run = @import("stage_descent_run.zig");
pub const machine = @import("stage_descent_machine.zig");

const std = @import("std");
test {
    std.testing.refAllDecls(@This());
}
const math = std.math;
const alg = @import("algebra.zig");
const finite = alg.Ops(f64).check;
const Q = alg.Rational;
const Allocator = std.mem.Allocator;
const routing = @import("routing.zig");
fn real(x: anytype) f64 {
    return @floatFromInt(x);
}

pub const Layer = struct {
    height: usize,
    child: usize,
    delayed: usize,
    log_volume: f64,
    log_budget: f64,
};
/// One record per nonterminal level. The first height below cutoff is
/// evaluated exactly. Logarithms allow symbolic heights far beyond word size.
pub fn schedule(a: Allocator, first: usize, cutoff: usize, w: u8, b0: usize, d: f64, kappa: f64, initial_log_budget: f64) ![]Layer {
    if (first == 0 or cutoff < 2 or w == 0 or w >= @bitSizeOf(usize) or !(d > 0 and d < 0.1 and kappa > 0 and kappa < 1)) return error.InvalidParameter;
    _ = try finite(initial_log_budget);
    var layers: std.ArrayList(Layer) = .empty;
    errdefer layers.deinit(a);
    var g = first;
    while (g >= cutoff) {
        const shrunk = g >> @intCast(w);
        if (shrunk <= b0) return error.HeightTooSmall;
        const child = shrunk - b0;
        const width = @ceil(math.pow(f64, real(g), 1 + kappa));
        try layers.append(a, .{ .height = g, .child = child, .delayed = 0, .log_volume = real(g) + @log2(width), .log_budget = initial_log_budget + 13 * real(layers.items.len) });
        g = child;
    }
    const t = @exp2(-real(w));
    for (layers.items, 0..) |*l, i| {
        const limit = math.pow(f64, real(l.height), 1 - d);
        var later = l.child;
        var j = i + 1;
        while (real(later) > limit and j < layers.items.len) : (j += 1) later = layers.items[j].child;
        if (real(later) > limit) later = @intFromFloat(@floor(limit));
        if (later == 0 or real(later) < t / 2 * limit or real(later) > 2 / t * limit) return error.InvalidDelay;
        l.delayed = later;
    }
    return layers.toOwnedSlice(a);
}

pub const Record = struct {
    total: Q,
    cross: Q,
    scale_t: Q,
    pub const Class = enum { discard, keep };
    /// Sum first, then separate the low-value class. Discarded terms are
    /// still part of the tensor decomposition.
    pub fn classify(cells: []const Record, u: Q, catalyst_length: Q) !Class {
        if (u.num <= 0 or catalyst_length.num < 0) return error.InvalidParameter;
        var total = Q.zero;
        var cross = Q.zero;
        var scale = Q.zero;
        for (cells) |r| {
            if (r.cross.num < 0 or r.scale_t.num < 0 or (try r.cross.add(r.scale_t)).order(r.total) == .gt) return error.InvalidRecord;
            total = try total.add(r.total);
            cross = try cross.add(r.cross);
            scale = try scale.add(r.scale_t);
        }
        if (total.order(try catalyst_length.add(try u.mul(Q.int(11)))) == .gt) return error.LengthExceeded;
        if (cross.order(try catalyst_length.sub(u)) == .lt) return .discard;
        if (scale.order(try u.mul(Q.int(12))) == .gt) return error.LengthExceeded;
        return .keep;
    }
};

pub const Allocation = struct {
    allocator: Allocator,
    cell_for_block: []usize,
    loads: []usize,
    pub fn deinit(self: *Allocation) void {
        self.allocator.free(self.cell_for_block);
        self.allocator.free(self.loads);
        self.* = undefined;
    }
};
const Block = struct {
    load: usize,
    index: usize,
    fn before(x: Block, y: Block) bool {
        return x.load > y.load or (x.load == y.load and x.index < y.index);
    }
};
pub fn distribute(a: Allocator, enabled: []const usize, cells: usize) !Allocation {
    if (cells == 0 or enabled.len == 0 or enabled.len % cells != 0) return error.InvalidDimension;
    const order = try a.alloc(Block, enabled.len);
    defer a.free(order);
    for (order, enabled, 0..) |*b, n, i| b.* = .{ .index = i, .load = n };
    try routing.sort(Block, a, order, Block.before);
    const dest = try a.alloc(usize, order.len);
    errdefer a.free(dest);
    const loads = try a.alloc(usize, cells);
    errdefer a.free(loads);
    @memset(loads, 0);
    for (order, 0..) |b, i| {
        dest[b.index] = i % cells;
        loads[i % cells] = try math.add(usize, loads[i % cells], b.load);
    }
    return .{ .allocator = a, .cell_for_block = dest, .loads = loads };
}

/// Exponent interval before the substitution and the post-sum accuracy.
pub const Precision = struct {
    low: i128,
    high: i128,
    final: i128,
    pub fn init(e: u64, w: u64, c1: u32, errors: u64) !Precision {
        if (e == 0 or w < e or errors == 0) return error.InvalidParameter;
        const high = 2048 * @as(i128, e);
        const lost = math.log2_int_ceil(u64, errors);
        return .{ .low = -high - (@as(i128, c1) + 2) * w, .high = high, .final = high - lost };
    }
    pub fn keep(p: Precision, j: i128) bool {
        return j >= p.low and j < p.high;
    }
};

pub const Grid = struct {
    axes: usize,
    side: usize,
    /// Number of rails owned by each cell per axis and catalyst pairs
    /// requested by each cell per axis. Reuse is allowed only in series.
    rails: usize,
    requests: usize,
    pub fn cells(g: Grid) !usize {
        if (g.axes == 0 or g.side < 2 or !math.isPowerOfTwo(g.side) or g.rails == 0) return error.InvalidGrid;
        if (g.requests > try math.mul(usize, g.side - 1, g.rails)) return error.NotEnoughRails;
        return math.powi(usize, g.side, g.axes);
    }
    pub const Rail = struct { owner: usize, axis: usize, index: usize };
    pub fn select(g: Grid, cell: usize, axis: usize, request: usize) !Rail {
        if (cell >= try g.cells() or axis >= g.axes or request >= g.requests) return error.InvalidIndex;
        const stride = try math.powi(usize, g.side, axis);
        const coord = cell / stride % g.side;
        const other = (coord + 1 + request / g.rails) % g.side;
        return .{ .owner = cell - coord * stride + other * stride, .axis = axis, .index = request % g.rails };
    }
    pub const Price = struct { rails: usize, pairs: usize, connecting: f64, excess: f64, unit_gap: f64 };
    /// Number cells lexicographically, with axis zero fastest and spacing 3.
    /// For a rail's two outer segments use a rationalized length difference.
    /// 'saving' is the substituted tensor's deficit in unscaled length units.
    pub fn price(g: Grid, a: Allocator, L: f64, saving: f64) !Price {
        const n = try g.cells();
        if (try finite(L) <= 1.5 * real(g.side) or try finite(saving) < 0) return error.InvalidParameter;
        const lines = try math.mul(usize, n, g.axes);
        const e = try math.mul(usize, lines, g.rails);
        const pairs = try math.mul(usize, lines, g.requests);
        const Ends = struct { left: f64, right: f64, transverse2: f64 };
        const ends = try a.alloc(Ends, e);
        defer a.free(ends);
        const mid = (real(g.side) - 1) / 2;
        for (0..n) |cell| {
            var stride: usize = 1;
            for (0..g.axes) |axis| {
                const x = 3 * (real(cell / stride % g.side) - mid);
                var transverse: f64 = 0;
                var c = cell;
                for (0..g.axes) |j| {
                    const y = 3 * (real(c % g.side) - mid);
                    if (j != axis) transverse += y * y;
                    c /= g.side;
                }
                @memset(ends[(cell * g.axes + axis) * g.rails ..][0..g.rails], .{ .left = x, .right = x, .transverse2 = transverse });
                stride *= g.side;
            }
        }
        for (0..n) |cell| for (0..g.axes) |axis| {
            const stride = try math.powi(usize, g.side, axis);
            const x = 3 * (real(cell / stride % g.side) - mid);
            for (0..g.requests) |i| {
                const r = try g.select(cell, axis, i);
                const v = &ends[(r.owner * g.axes + axis) * g.rails + r.index];
                v.left = @min(v.left, x - 1);
                v.right = @max(v.right, x + 1);
            }
        };
        var excess: f64 = 0;
        for (ends) |v| for ([_]f64{ L + v.left, L - v.right }) |dx| {
            excess += v.transverse2 / (math.hypot(dx, @sqrt(v.transverse2)) + dx);
        };
        return .{ .rails = e, .pairs = pairs, .connecting = try finite(2 * L * real(e) - 2 * real(pairs) + excess), .excess = excess, .unit_gap = try finite((saving - excess) / L) };
    }
};

test "short and delayed heights and disjoint volume counters" {
    const a = std.testing.allocator;
    const ls = try schedule(a, 4096, 32, 2, 1, 0.04, 0.09, 100);
    defer a.free(ls);
    try std.testing.expectEqual(4, ls.len);
    try std.testing.expectEqual(1023, ls[0].child);
    try std.testing.expectEqual(ls[0].child, ls[0].delayed);
    try std.testing.expectEqual(139, ls[3].log_budget);
    const p = try Precision.init(1, 20, 100, 64);
    try std.testing.expect(!p.keep(2048) and p.keep(2047) and p.keep(p.low) and p.final >= 1800);
    const rec = Record{ .total = Q.int(131), .cross = Q.int(11), .scale_t = Q.int(120) };
    try std.testing.expectEqual(Record.Class.keep, try Record.classify(&.{rec}, Q.int(10), Q.int(21)));
    try std.testing.expectEqual(Record.Class.discard, try Record.classify(&.{rec}, Q.int(10), Q.int(22)));
}
test "cyclic placement uses stable tie-breaking" {
    var d = try distribute(std.testing.allocator, &.{ 1, 6, 9, 4, 9, 0 }, 3);
    defer d.deinit();
    try std.testing.expectEqualSlices(usize, &.{ 1, 2, 0, 0, 1, 2 }, d.cell_for_block);
    try std.testing.expectEqualSlices(usize, &.{ 13, 10, 6 }, d.loads);
}
test "series catalysts debit each length exactly once" {
    const a = std.testing.allocator;
    const g = Grid{ .axes = 1, .side = 4, .rails = 2, .requests = 5 };
    const p = try g.price(a, 100, 20);
    try std.testing.expectEqual(8, p.rails);
    try std.testing.expectEqual(20, p.pairs);
    try std.testing.expectEqual(1560, p.connecting);
    try std.testing.expectEqual(0, p.excess);
    const g2 = Grid{ .axes = 2, .side = 4, .rails = 2, .requests = 5 };
    const p2 = try g2.price(a, 1000, 10);
    try std.testing.expect(p2.excess > 0 and p2.unit_gap > 0);
    for (0..16) |cell| for (0..2) |axis| {
        var used: [32]bool = @splat(false);
        for (0..g2.requests) |i| {
            const r = try g2.select(cell, axis, i);
            try std.testing.expect(r.owner != cell and !used[2 * r.owner + r.index]);
            used[2 * r.owner + r.index] = true;
        }
    };
}
