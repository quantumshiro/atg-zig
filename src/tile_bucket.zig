//! Sparse signed syndrome buckets of §8. For integer residuals we can
//! derandomize the choice of the full syndrome and local signs without
//! visiting all boundary labelings or all possible sign maps.
const std = @import("std");
const math = std.math;
const Plan = @import("tiling.zig").Plan;
const Allocator = std.mem.Allocator;

/// A term of the small error on the stack, with one independent digit
/// for each (tile, copy, port). Rows must have distinct digit strings.
pub const Entry = struct { digits: []const usize, coefficient: i64 };

/// Flip the sign precisely when this one leg has this value.
pub const Flip = struct {
    index: usize,
    symbol: usize,

    fn less(x: Flip, y: Flip) bool {
        return x.index < y.index or (x.index == y.index and x.symbol < y.symbol);
    }
};

const Pair = struct {
    left: usize,
    right: usize,
    last: Flip,

    fn less(_: void, x: Pair, y: Pair) bool {
        return x.last.less(y.last);
    }
};

pub const Limits = struct {
    max_rows: usize = 4096,
    max_cells: usize = 1_000_000,
    max_pairs: usize = 1_000_000,
};

pub const Choice = struct {
    allocator: Allocator,
    rhs: []usize,
    flips: []Flip,
    /// Squared norm of the original sparse tensor.
    energy: u256,
    /// Bound on the reduced energy, obtained by successive floor division
    /// by the moduli at the checks having no external leg.
    limit: u256,
    /// Squared mass after fixing the internal checks.
    kept: u256,
    /// Sum of squares over distinct syndromes after cancellation.
    /// The squared norm of the boundary tensor is this times the
    /// cardinality of the kernel on the external variables.
    reduced: u256,

    pub fn deinit(c: *Choice) void {
        c.allocator.free(c.rhs);
        c.allocator.free(c.flips);
        c.* = undefined;
    }

    pub fn at(c: Choice, p: Plan, entries: []const Entry, y: []const usize) !i256 {
        return contract(p, c.rhs, c.flips, entries, y);
    }
};

fn checkWord(p: Plan, digits: []const usize) !void {
    const count = try math.mul(usize, p.ports, try p.volume());
    if (digits.len != count) return error.InvalidShape;
    for (digits, 0..) |x, i| if (x >= (try p.port(i % p.ports)).dim) return error.InvalidSymbol;
}

fn validate(p: Plan, rhs: []const usize, flips: []const Flip, y: []const usize) !void {
    const sz = try p.shape();
    if (rhs.len != sz.syndrome or y.len != sz.outer) return error.InvalidShape;
    for (rhs, 0..) |x, i| if (x >= p.target.labels[i % p.target.labels.len].dim) return error.InvalidSymbol;
    for (y, 0..) |x, i| if (x >= (try p.port(i / (p.outside * p.copies))).dim) return error.InvalidSymbol;
    const n = try math.mul(usize, p.ports, try p.volume());
    for (flips) |f| {
        if (f.index >= n) return error.IndexOutOfRange;
        if (f.symbol >= (try p.port(f.index % p.ports)).dim) return error.InvalidSymbol;
    }
}

fn passes(p: Plan, rhs: []const usize, digits: []const usize, y: []const usize) !bool {
    if (rhs.len == 0) return true;
    for (0..p.checks) |c| for (0..p.copies) |k| {
        var i: usize = 0;
        for (p.target.labels, 0..) |l, j| {
            var sum: usize = 0;
            for (l.sites) |_| {
                const x = switch (try p.unplug(i, c)) {
                    .tile => |t| digits[(t * p.copies + k) * p.ports + i],
                    .outside => |u| y[(i * p.outside + u) * p.copies + k],
                };
                sum = if (sum >= l.dim - x) sum - (l.dim - x) else sum + x;
                i += 1;
            }
            if (sum != rhs[(c * p.copies + k) * p.target.labels.len + j]) return false;
        }
    };
    return true;
}

/// Evaluate an arbitrary signed sparse contraction at one exterior
/// configuration. A common dyadic scale on all coefficients factors out.
pub fn contract(p: Plan, rhs: []const usize, flips: []const Flip, entries: []const Entry, y: []const usize) !i256 {
    try validate(p, rhs, flips, y);
    var result: i256 = 0;
    for (entries) |e| {
        try checkWord(p, e.digits);
        if (!try passes(p, rhs, e.digits, y)) continue;
        var v: i256 = e.coefficient;
        for (flips) |f| if (e.digits[f.index] == f.symbol) {
            v = -v;
        };
        result += v;
    }
    return result;
}

/// Evaluate the ideal boundary by decoding instead of expanding the
/// shared product. Outside the signed support the coefficient is zero.
pub fn ideal(a: Allocator, p: Plan, rhs: []const usize, flips: []const Flip, y: []const usize) !i8 {
    try validate(p, rhs, flips, y);
    const sz = try p.shape();
    if (sz.inner == 0) return 1;
    const x = try a.alloc(usize, sz.inner);
    defer a.free(x);
    const recovered = try a.alloc(usize, sz.outer);
    defer a.free(recovered);
    const v = try a.alloc(usize, sz.incoming);
    defer a.free(v);
    const pivots = try a.alloc(usize, p.target.labels.len);
    defer a.free(pivots);
    @memset(pivots, 0);
    var offset: usize = 0;
    var next: usize = 0;
    const stride = p.outside * p.copies;
    for (p.target.labels) |l| {
        const n = (l.sites.len - 1) * stride;
        @memcpy(v[next..][0..n], y[offset + stride ..][0..n]);
        next += n;
        offset += stride + n;
    }
    try p.decode(pivots, rhs, v, x, recovered);
    if (!std.mem.eql(usize, y, recovered)) return 0;
    var sign: i8 = 1;
    for (flips) |f| {
        const port = try p.port(f.index % p.ports);
        if (x[(f.index / p.ports) * p.target.labels.len + port.label] == f.symbol) sign = -sign;
    }
    return sign;
}

fn square(w: i128) u256 {
    return @as(u256, @abs(w)) * @abs(w);
}

/// The last independent sign in a cross term between distinct words.
/// Signs are ordered by the leg and then by the symbol.
fn lastDifference(x: []const usize, y: []const usize) !Flip {
    var i = x.len;
    while (i > 0) {
        i -= 1;
        if (x[i] != y[i]) return .{ .index = i, .symbol = @max(x[i], y[i]) };
    }
    return error.DuplicateRow;
}

/// Deterministic form of the mean-square choice of syndrome and signs.
///
/// A check with an exterior leg has equally many solutions for all
/// right hand sides, by cyclic translation of that leg. For other
/// checks keep a lightest digit class. Two surviving rows interact
/// only if all their internal check sums are equal. Charge their
/// cross term to its last varying sign, choosing that sign when all
/// earlier ones are known. Each charged group then contributes ≤ 0.
pub fn choose(a: Allocator, p: Plan, entries: []const Entry, limits: Limits) !Choice {
    const sz = try p.shape();
    const rows = entries.len;
    const cells = try math.mul(usize, sz.syndrome, rows);
    const comparisons = (try math.mul(usize, rows, rows -| 1)) / 2;
    if (rows > limits.max_rows or cells > limits.max_cells or sz.syndrome > limits.max_cells or comparisons > limits.max_pairs) return error.OperationBudgetExceeded;
    const rhs = try a.alloc(usize, sz.syndrome);
    errdefer a.free(rhs);
    @memset(rhs, 0);
    const sums = try a.alloc(usize, cells);
    defer a.free(sums);
    @memset(sums, 0);
    const coeff = try a.alloc(i128, rows);
    defer a.free(coeff);
    var total: u256 = 0;
    for (entries, 0..) |e, m| {
        try checkWord(p, e.digits);
        for (entries[0..m]) |other| if (std.mem.eql(usize, e.digits, other.digits)) return error.DuplicateRow;
        coeff[m] = e.coefficient;
        total += square(e.coefficient);
        for (e.digits, 0..) |digit, index| {
            const i = index % p.ports;
            const k = index / p.ports % p.copies;
            const t = index / p.ports / p.copies;
            const port = try p.port(i);
            const c = try p.plug(i, .{ .tile = t });
            const s = &sums[m * sz.syndrome + (c * p.copies + k) * p.target.labels.len + port.label];
            s.* = if (s.* >= port.dim - digit) s.* - (port.dim - digit) else s.* + digit;
        }
    }
    var limit = total;
    const weights = try a.alloc(u256, try math.add(usize, rows, 1));
    defer a.free(weights);
    if (sz.syndrome > 0) for (0..p.checks) |c| {
        var first: usize = 0;
        for (p.target.labels, 0..) |l, j| {
            const base = first;
            first += l.sites.len;
            var free = false;
            for (base..first) |i| if ((try p.unplug(i, c)) == .outside) {
                free = true;
                break;
            };
            if (free or l.dim == 1) continue;
            for (0..p.copies) |k| {
                const pos = (c * p.copies + k) * p.target.labels.len + j;
                // More symbols than rows implies a missing symbol in
                // 0..rows, even for alphabets near maxInt(usize).
                const bins = weights[0..@min(l.dim, weights.len)];
                @memset(bins, 0);
                for (coeff, 0..) |v, m| {
                    const x = sums[m * sz.syndrome + pos];
                    if (x < bins.len) bins[x] += square(v);
                }
                var best: usize = 0;
                for (bins, 0..) |w, i| if (w < bins[best]) {
                    best = i;
                };
                rhs[pos] = best;
                limit /= l.dim;
                for (coeff, 0..) |*v, m| {
                    if (sums[m * sz.syndrome + pos] != best) v.* = 0;
                }
            }
        }
    };
    var pairs: std.ArrayList(Pair) = .empty;
    defer pairs.deinit(a);
    var kept: u256 = 0;
    for (coeff, 0..) |v, i| {
        if (v == 0) continue;
        kept += square(v);
        for (coeff[0..i], 0..) |w, j| {
            if (w == 0 or !std.mem.eql(usize, sums[i * sz.syndrome ..][0..sz.syndrome], sums[j * sz.syndrome ..][0..sz.syndrome])) continue;
            try pairs.append(a, .{ .left = j, .right = i, .last = try lastDifference(entries[i].digits, entries[j].digits) });
        }
    }
    std.mem.sort(Pair, pairs.items, {}, Pair.less);
    var flips: std.ArrayList(Flip) = .empty;
    defer flips.deinit(a);
    var reduced: i256 = @intCast(kept);
    var cursor: usize = 0;
    while (cursor < pairs.items.len) {
        const last = pairs.items[cursor].last;
        var cross: i256 = 0;
        while (cursor < pairs.items.len and std.meta.eql(last, pairs.items[cursor].last)) : (cursor += 1) {
            const edge = pairs.items[cursor];
            cross += @as(i256, coeff[edge.left]) * coeff[edge.right];
        }
        if (cross > 0) {
            try flips.append(a, last);
            for (entries, coeff) |e, *w| if (e.digits[last.index] == last.symbol) {
                w.* = -w.*;
            };
            cross = -cross;
        }
        reduced += 2 * cross;
    }
    if (reduced < 0 or reduced > kept or kept > limit) return error.EnergyMismatch;
    return .{ .allocator = a, .rhs = rhs, .flips = try flips.toOwnedSlice(a), .energy = total, .kept = kept, .limit = limit, .reduced = @intCast(reduced) };
}

test "local sign choice annihilates a collision after fixing closed checks" {
    const p = try Plan.init(.{ .sites = 2, .labels = &.{.{ .sites = &.{ 0, 1 }, .dim = 2 }} }, 2, 1);
    // The two fully internal checks have coordinates (1,1,k).
    var words = [_][16]usize{@splat(0)} ** 8;
    var entries: [8]Entry = undefined;
    for (&entries, &words, 0..) |*e, *digits, i| {
        // Tile indices (0,1,k) at port 0 and (1,0,k) at port 1.
        digits[4] = (i & 1) ^ ((i >> 2) & 1);
        digits[9] = (i >> 2) & 1;
        digits[6] = (i >> 1) & 1;
        e.* = .{ .digits = digits, .coefficient = if (i % 4 == 3) 1 else 4 };
    }
    const a = std.testing.allocator;
    var choice = try choose(a, p, &entries, .{});
    defer choice.deinit();
    try std.testing.expectEqual(98, choice.energy);
    try std.testing.expectEqual(24, choice.limit);
    try std.testing.expectEqual(2, choice.kept);
    try std.testing.expectEqual(0, choice.reduced);
    try std.testing.expectEqual(1, choice.flips.len);
    const y = [_]usize{0} ** 38;
    try std.testing.expectEqual(2, try contract(p, choice.rhs, &.{}, &entries, &y));
    try std.testing.expectEqual(0, try choice.at(p, &entries, &y));
    try std.testing.expectError(error.DuplicateRow, choose(a, p, &.{ entries[0], entries[0] }, .{}));
    try std.testing.expectError(error.OperationBudgetExceeded, choose(a, p, &entries, .{ .max_pairs = 27 }));
}

test "signed ideal boundary agrees with direct contraction on every exterior word" {
    var bytes: [512]u8 = undefined;
    var scratch = std.heap.FixedBufferAllocator.init(&bytes);
    const a = scratch.allocator();
    const p = try Plan.init(.{ .sites = 2, .labels = &.{.{ .sites = &.{ 0, 1 }, .dim = 2 }} }, 1, 1);
    const rhs = [_]usize{ 1, 0, 1, 1, 1, 0, 1, 0 };
    const flips = [_]Flip{.{ .index = 0, .symbol = 1 }};
    const entries = [_]Entry{ .{ .digits = &.{ 0, 0 }, .coefficient = 1 }, .{ .digits = &.{ 1, 1 }, .coefficient = 1 } };
    var y: [14]usize = undefined;
    var count = [2]usize{ 0, 0 };
    for (0..16384) |i| {
        for (&y, 0..) |*x, j| x.* = (i >> @intCast(j)) & 1;
        scratch.reset();
        const actual = try ideal(a, p, &rhs, &flips, &y);
        try std.testing.expectEqual(try contract(p, &rhs, &flips, &entries, &y), actual);
        if (actual != 0) count[@intFromBool(actual < 0)] += 1;
    }
    try std.testing.expectEqual([2]usize{ 64, 64 }, count);
}
