//! Section 7.1. Signed endpoint interpolation on a uniform grid.
//! A row can be evaluated from ordered subsets without visiting the
//! exponentially many possible register values or input coordinates.
const std = @import("std");
const alg = @import("algebra.zig");
const Q = alg.Rational;
const Tensor = @import("tensor.zig").Tensor;
const A = std.mem.Allocator;
const math = std.math;
const layout = @import("layout.zig");

fn valid(q: Q) !void {
    if (q.den <= 0 or !(try Q.init(q.num, q.den)).eql(q)) return error.InvalidRational;
}

pub const Register = struct {
    left: []const usize,
    right: []const usize,
};

pub const Cut = struct {
    size: usize,
    degree: usize,
    slope: i16,

    fn check(self: Cut, tag: Register) !void {
        for ([_][]const usize{ tag.left, tag.right }) |set| {
            if (set.len != self.degree) return error.InvalidDegree;
            for (set, 0..) |x, i| if (x >= self.size or (i != 0 and x <= set[i - 1]))
                return error.InvalidSubset;
        }
    }

    /// For one output letter and fixed register ends each nonzero
    /// branch has the same unique input. Off the diagonal, the branches
    /// have opposite signs. A zero row is returned as null.
    fn step(self: Cut, output: usize, tag: Register) ?struct {
        input: usize,
        up: i8,
        down: i8,
    } {
        var l: usize = 0;
        var r: usize = 0;
        var left: ?usize = null;
        var right: ?usize = null;
        var shared = false;
        while (l < self.degree or r < self.degree) {
            if (l < self.degree and (r == self.degree or tag.left[l] < tag.right[r])) {
                if (left != null) return null;
                left = l;
                l += 1;
            } else if (r < self.degree and (l == self.degree or tag.left[l] > tag.right[r])) {
                if (right != null or tag.right[r] != output) return null;
                right = r;
                r += 1;
            } else {
                if (tag.left[l] == output) shared = true;
                l += 1;
                r += 1;
            }
        }
        if (left) |j| {
            const sign: i8 = if ((j ^ right.?) & 1 == 0) 1 else -1;
            return .{ .input = tag.left[j], .up = -sign, .down = sign };
        }
        return .{ .input = output, .up = @intFromBool(!shared), .down = @intFromBool(shared) };
    }

    pub fn coefficient(self: Cut, output: usize, input: usize, tag: Register, upward: bool) !i8 {
        if (output >= self.size or input >= self.size) return error.InvalidIndex;
        try self.check(tag);
        const hop = self.step(output, tag) orelse return 0;
        return if (hop.input != input) 0 else if (upward) hop.up else hop.down;
    }
};

pub const Fees = struct {
    start: Q,
    finish: Q,
    pub fn mean(self: Fees, t: Q) !Q {
        try valid(t);
        if (t.num < 0 or t.order(Q.one) == .gt) return error.InvalidWeight;
        return (try (try Q.one.sub(t)).mul(self.start)).add(try t.mul(self.finish));
    }
};

/// With fixed tags, only these first-upward-step choices can survive
/// summation over branches with identical fees and deterministic tie breaks.
pub const Paths = struct {
    input: usize,
    base: u8,
    toggle: u8,
    sign: i8,

    pub fn mask(self: Paths, alternate: bool) u8 {
        return if (alternate) self.base | self.toggle else self.base;
    }
};

pub const Grid = struct {
    m: u8,

    pub fn init(m: u8) !Grid {
        if (m == 0 or @as(u16, m) * m >= @bitSizeOf(usize) or m > 7) return error.InvalidGrid;
        return .{ .m = m };
    }
    pub fn bits(g: Grid) u8 {
        return g.m * g.m;
    }
    pub fn steps(g: Grid) u8 {
        return g.m + 1;
    }
    pub fn cut(g: Grid, index: usize) !Cut {
        _ = try Grid.init(g.m);
        if (index >= g.steps()) return error.InvalidIndex;
        const h = g.bits();
        const p = @as(usize, 1) << @intCast(h);
        const slope: i16 = 2 * @as(i16, g.m) * @as(i16, @intCast(index)) - h;
        const half = try math.divCeil(usize, p, 1 + (@as(usize, 1) << @intCast(@abs(slope))));
        return .{ .size = p, .slope = slope, .degree = if (slope < 0) p - half else half };
    }

    /// Prices in bits per unit distance after subtracting the returned
    /// diagonal. Bit j in branch selects the upward factor at cut j.
    pub fn fee(g: Grid, t: Q, branch: u8) !Fees {
        _ = try Grid.init(g.m);
        try valid(t);
        if (t.num < 0 or t.order(Q.one) == .gt) return error.InvalidWeight;
        if (@as(u16, branch) >> @intCast(g.steps()) != 0) return error.InvalidBranch;
        const h = Q.int(g.bits());
        if (branch == 0) {
            const start = try Q.one.sub(try t.mul(h));
            return .{ .start = start, .finish = try start.add(h) };
        }
        const j = @ctz(branch);
        const c = Q.int((try g.cut(j)).slope);
        const finish = try Q.one.add(try (try Q.one.sub(t)).mul(c));
        const move = if (j == 0) h else try Q.one.sub(Q.int((try g.cut(j - 1)).slope));
        return .{ .start = try finish.add(move), .finish = finish };
    }

    pub fn paths(g: Grid, output: usize, tags: []const Register) !?Paths {
        _ = try Grid.init(g.m);
        if (tags.len != g.steps()) return error.InvalidShape;
        if (output >= (try g.cut(0)).size) return error.InvalidIndex;
        for (tags, 0..) |tag, j| try (try g.cut(j)).check(tag);
        var symbol = output;
        var base: u8 = 0;
        var free: u8 = 0;
        var sign: i8 = 1;
        var j = tags.len;
        while (j > 0) {
            j -= 1;
            const link = (try g.cut(j)).step(symbol, tags[j]) orelse return null;
            symbol = link.input;
            const bit = @as(u8, 1) << @intCast(j);
            if (link.down == 0) {
                base |= bit;
                sign *= link.up;
            } else {
                if (link.up != 0) free |= bit;
                sign *= link.down;
            }
        }
        // Flip the last free choice. Whenever a prior upward step
        // exists this pairs equal fees with opposite coefficients.
        const toggle = if (free == 0) 0 else @as(u8, 1) << @intCast(7 - @clz(free));
        if (toggle != 0 and (base & (toggle - 1)) != 0) return null;
        return .{ .input = symbol, .base = base, .toggle = toggle, .sign = sign };
    }
};

pub const Choice = struct {
    finish: []const bool,
    weight: Q,
    cost: Q,
};
pub const Block = struct {
    owner: usize,
    shift: u8,
    marginal: Q,
    length: Q,
};

pub const Pick = struct {
    index: usize,
    adjusted: Q,
};

pub const Row = struct {
    a: A,
    input: []usize,
    weights: []i128,

    pub fn deinit(r: *Row) void {
        r.a.free(r.input);
        r.a.free(r.weights);
        r.* = undefined;
    }

    pub fn mass(r: Row) !u128 {
        var n: u128 = 0;
        for (r.weights) |v| n = try math.add(u128, n, @abs(v));
        return n;
    }

    pub fn apply(r: Row, comptime K: type, values: []const Tensor(K)) !K {
        if (r.weights.len != values.len) return error.InvalidShape;
        const R = alg.Ops(K);
        var x = R.zero;
        for (values, r.weights) |v, w| {
            if (w == 0) continue;
            x = try R.add(x, try R.mul(try R.fromInt(w), try v.get(r.input)));
        }
        return x;
    }
};

/// Borrows the dimensions, choices and each choice's endpoint vector.
/// Register pairs are in block order, then increasing cut order.
/// Positions are needed through their distances and a selector width.
pub const Plan = struct {
    a: A,
    dims: []const usize,
    choices: []const Choice,
    grid: Grid,
    blocks: []Block,
    selector_bits: usize,
    adjusted_upper: Q,
    expected: Q,

    pub fn init(a: A, g: Grid, dims: []const usize, lengths: []const Q, choices: []const Choice, width: Q) !Plan {
        _ = try Grid.init(g.m);
        if (dims.len != lengths.len or choices.len == 0) return error.InvalidShape;
        try valid(width);
        if (width.num < 0) return error.InvalidWidth;
        var total = Q.zero;
        var expected = Q.zero;
        for (choices) |choice| {
            if (choice.finish.len != dims.len) return error.InvalidShape;
            try valid(choice.weight);
            try valid(choice.cost);
            if (choice.weight.num < 0) return error.InvalidWeight;
            total = try total.add(choice.weight);
            expected = try expected.add(try choice.weight.mul(choice.cost));
        }
        if (!total.eql(Q.one)) return error.InvalidWeight;
        var blocks: std.ArrayList(Block) = .empty;
        errdefer blocks.deinit(a);
        var upper = expected;
        for (dims, lengths, 0..) |d, len, i| {
            if (d == 0) return error.InvalidDimension;
            try valid(len);
            if (len.num < 0 or len.order(width) == .gt) return error.InvalidWidth;
            var t = Q.zero;
            for (choices) |ch| if (ch.finish[i]) {
                t = try t.add(ch.weight);
            };
            const width_bits: u8 = @intCast(@bitSizeOf(usize) - @as(usize, @clz(d - 1)));
            var s: u8 = 0;
            while (s < width_bits) : (s += g.bits()) {
                try blocks.append(a, .{ .owner = i, .shift = s, .marginal = t, .length = len });
                upper = try upper.add(try len.mul(Q.int(2 * g.steps())));
            }
        }
        const selector = try math.mul(usize, blocks.items.len, g.steps());
        upper = try upper.add(try width.mul(Q.int(selector)));
        return .{ .a = a, .grid = g, .blocks = try blocks.toOwnedSlice(a), .choices = choices, .dims = dims, .selector_bits = selector, .expected = expected, .adjusted_upper = upper };
    }

    pub fn deinit(p: *Plan) void {
        p.a.free(p.blocks);
        p.* = undefined;
    }

    /// Choose the least adjusted cost over the support of the joint
    /// law. The lowest index wins ties, independently of input values.
    pub fn pick(p: Plan, branches: []const u8) !Pick {
        if (branches.len != p.blocks.len) return error.InvalidShape;
        var best: ?Pick = null;
        for (p.choices, 0..) |choice, i| {
            if (choice.weight.num == 0) continue;
            var bill = choice.cost;
            for (branches, p.blocks) |branch, block| {
                const fees = try p.grid.fee(block.marginal, branch);
                bill = try bill.add(try block.length.mul(if (choice.finish[block.owner]) fees.finish else fees.start));
            }
            if (best == null or best.?.adjusted.order(bill) == .gt) best = .{ .index = i, .adjusted = bill };
        }
        return best orelse error.InvalidWeight;
    }

    /// Compute one row of the signed operator in exact integer arithmetic.
    /// Only combinations left after pairing opposite signs count toward
    /// max_terms. A padded symbol outside the input dimension is zero.
    pub fn row(p: Plan, a: A, output: []const usize, tags: []const Register, max_terms: usize) !Row {
        if (output.len != p.dims.len or tags.len != p.selector_bits) return error.InvalidShape;
        for (p.dims, output) |d, x| if (x >= d) return error.InvalidIndex;
        const input = try a.alloc(usize, p.dims.len);
        errdefer a.free(input);
        @memset(input, 0);
        const weights = try a.alloc(i128, p.choices.len);
        errdefer a.free(weights);
        @memset(weights, 0);
        const out = Row{ .a = a, .input = input, .weights = weights };
        const options = try a.alloc(Paths, p.blocks.len);
        defer a.free(options);
        const path = try a.alloc(u8, p.blocks.len);
        defer a.free(path);
        const mask = (try p.grid.cut(0)).size - 1;
        var count: usize = 1;
        var alive = true;
        var sign: i128 = 1;
        for (p.blocks, 0..) |block, i| {
            const subset = tags[i * p.grid.steps() ..][0..p.grid.steps()];
            if (block.length.num == 0) for (subset) |tag| {
                if (!std.mem.eql(usize, tag.left, tag.right)) return error.CoincidentEndpoints;
            };
            const letter = (output[block.owner] >> @intCast(block.shift)) & mask;
            const link = try p.grid.paths(letter, subset) orelse {
                alive = false;
                continue;
            };
            options[i] = link;
            if (link.input > @as(usize, math.maxInt(usize)) >> @as(math.Log2Int(usize), @intCast(block.shift))) {
                alive = false;
                continue;
            }
            input[block.owner] |= link.input << @intCast(block.shift);
            if (input[block.owner] >= p.dims[block.owner]) alive = false;
            sign *= link.sign;
        }
        if (!alive) {
            @memset(input, 0);
            return out;
        }
        for (options) |opt| if (opt.toggle != 0) {
            if (count > max_terms / 2) return error.TermLimit;
            count *= 2;
        };
        if (count > max_terms) return error.TermLimit;
        for (0..count) |n| {
            var word = n;
            for (options, path) |opt, *v| {
                v.* = opt.mask(word & 1 != 0);
                if (opt.toggle != 0) word >>= 1;
            }
            const chosen = try p.pick(path);
            const coefficient = if (@popCount(n) & 1 == 0) sign else -sign;
            weights[chosen.index] = try math.add(i128, weights[chosen.index], coefficient);
        }
        return out;
    }
};

test "every sparse sign and entry agrees with both explicit exterior matrices" {
    const a = std.testing.allocator;
    const movement = @import("movement.zig");
    const comb = @import("combinatorics.zig");
    var u: [5]usize = undefined;
    var v: [5]usize = undefined;
    for (2..6) |size| for (1..size) |degree| {
        const cut = Cut{ .size = size, .degree = degree, .slope = 0 };
        for (0..size) |i| for (0..size) |j| for ([_]bool{ false, true }) |upward| {
            var op = try movement.transfer(i64, a, size, degree, i, j, if (upward) .create_first else .contract_first);
            defer op.deinit();
            for (0..op.cols) |left| {
                try comb.subset(size, left, u[0..degree]);
                for (0..op.rows) |right| {
                    try comb.subset(size, right, v[0..degree]);
                    const val = try cut.coefficient(i, j, .{ .left = u[0..degree], .right = v[0..degree] }, upward);
                    try std.testing.expectEqual(op.get(right, left), val);
                }
            }
        };
    };
}

test "uniform grid has exact rational mean prices even at endpoint probabilities" {
    var m: u8 = 1;
    while (m <= 7 and @as(usize, m) * m < @bitSizeOf(usize)) : (m += 1) {
        const g = try Grid.init(m);
        for (0..g.steps()) |j| {
            const cut = try g.cut(j);
            try std.testing.expect(cut.degree > 0 and cut.degree < cut.size);
            const f = try @import("movement.zig").Split.init(g.bits(), @floatFromInt(cut.slope));
            try std.testing.expectEqual(f.d, cut.degree);
        }
        for (0..9) |num| {
            const t = try Q.init(num, 8);
            for (0..@as(usize, 1) << @intCast(g.steps())) |branch| {
                const fees = try g.fee(t, @intCast(branch));
                try std.testing.expect((try fees.mean(t)).order(Q.int(2 * g.steps())) != .gt);
            }
        }
    }
}

const binary = [_]Choice{
    .{ .finish = &.{false}, .weight = Q.init(1, 2) catch unreachable, .cost = Q.zero },
    .{ .finish = &.{true}, .weight = Q.init(1, 2) catch unreachable, .cost = Q.zero },
};
fn reg(u: usize, v: usize) Register {
    const sets = struct {
        const data = [_][1]usize{ .{0}, .{1} };
    };
    return .{ .left = &sets.data[u], .right = &sets.data[v] };
}

test "padded alphabet, mixed endpoints and every pair of returned registers" {
    const a = std.testing.allocator;
    var p = try Plan.init(a, try Grid.init(1), &.{3}, &.{Q.one}, &binary, Q.one);
    defer p.deinit();
    try std.testing.expectEqual(4, p.selector_bits);
    var values = try Tensor(i64).fromSlice(a, &.{3}, &.{ 1, -3, 5 });
    defer values.deinit();
    var tag: [4]Register = undefined;
    var mixed = false;
    for (0..256) |index| {
        var digits: [8]usize = undefined;
        try layout.decode(&@as([8]usize, @splat(2)), index, &digits);
        var diagonal = true;
        for (&tag, 0..) |*r, j| {
            r.* = reg(digits[2 * j], digits[2 * j + 1]);
            diagonal = diagonal and digits[2 * j] == digits[2 * j + 1];
        }
        for (0..3) |x| {
            var row = try p.row(a, &.{x}, &tag, 4);
            defer row.deinit();
            const mass = try row.mass();
            if (mass > 1) mixed = true;
            const result = try row.apply(i64, &.{ values, values });
            try std.testing.expectEqual(if (diagonal) values.data[x] else 0, result);
        }
    }
    try std.testing.expect(mixed);
}

test "invalid or excessive plans reject before emitting a row" {
    const a = std.testing.allocator;
    try std.testing.expectError(error.InvalidGrid, Grid.init(8));
    const g = try Grid.init(1);
    try std.testing.expectError(error.InvalidBranch, g.fee(Q.one, 4));
    try std.testing.expectError(error.InvalidWeight, Plan.init(a, g, &.{3}, &.{Q.one}, binary[0..1], Q.one));
    var p = try Plan.init(a, g, &.{2}, &.{Q.one}, &binary, Q.one);
    defer p.deinit();
    try std.testing.expectError(error.InvalidSubset, p.row(a, &.{0}, &.{ reg(0, 0), .{ .left = &.{0}, .right = &.{2} } }, 100));
    try std.testing.expectError(error.TermLimit, p.row(a, &.{1}, &.{ reg(0, 1), reg(1, 1) }, 1));
    var fixed = try Plan.init(a, g, &.{2}, &.{Q.zero}, &binary, Q.zero);
    defer fixed.deinit();
    try std.testing.expectError(error.CoincidentEndpoints, fixed.row(a, &.{0}, &.{ reg(0, 1), reg(0, 0) }, 100));
}

test "compressed rows match unpaired expansion with a correlated two-leg law" {
    const a = std.testing.allocator;
    const choices = [_]Choice{
        .{ .finish = &.{ false, true }, .weight = try Q.init(1, 3), .cost = Q.one },
        .{ .finish = &.{ true, false }, .weight = try Q.init(2, 3), .cost = try Q.init(3, 2) },
    };
    const g = try Grid.init(1);
    var p = try Plan.init(a, g, &.{ 2, 2 }, &.{ Q.one, Q.int(2) }, &choices, Q.int(2));
    defer p.deinit();
    var tags: [4]Register = undefined;
    var chosen: [16]usize = undefined;
    for (0..16) |k| {
        const ch = try p.pick(&.{ @intCast(k & 3), @intCast(k >> 2) });
        chosen[k] = ch.index;
        try std.testing.expect((try ch.adjusted.add(Q.int(8))).order(p.adjusted_upper) != .gt);
    }
    for (0..256) |index| {
        var digits: [8]usize = undefined;
        try layout.decode(&@as([8]usize, @splat(2)), index, &digits);
        for (&tags, 0..) |*r, j| r.* = reg(digits[2 * j], digits[2 * j + 1]);
        var coeff: [2][4][2][2]i128 = @splat(@splat(@splat(@splat(0))));
        for (0..2) |i| for (0..4) |branch| for (0..2) |x| for (0..2) |y| for (0..2) |l| {
            const a0 = try (try g.cut(0)).coefficient(l, x, tags[2 * i], branch & 1 != 0);
            const b0 = try (try g.cut(1)).coefficient(y, l, tags[2 * i + 1], branch & 2 != 0);
            coeff[i][branch][x][y] += a0 * b0;
        };
        for (0..2) |u| for (0..2) |v| {
            var row = try p.row(a, &.{ u, v }, &tags, 4);
            defer row.deinit();
            for (0..2) |x| for (0..2) |y| {
                var expected = [2]i128{ 0, 0 };
                for (chosen, 0..) |k, b| expected[k] += coeff[0][b & 3][x][u] * coeff[1][b >> 2][y][v];
                if (x == row.input[0] and y == row.input[1]) {
                    try std.testing.expectEqualSlices(i128, &expected, row.weights);
                } else try std.testing.expectEqualSlices(i128, &.{ 0, 0 }, &expected);
            };
        };
    }
}

test "large grid, inverted signs and sparse surviving branches" {
    const a = std.testing.allocator;
    const g = try Grid.init(2);
    var p = try Plan.init(a, g, &.{16}, &.{Q.one}, &binary, Q.one);
    defer p.deinit();
    const u = [_]usize{ 0, 2, 3, 4, 5, 6, 7, 8 };
    const v = [_]usize{ 0, 1, 2, 3, 4, 5, 6, 8 };
    const first = [_]usize{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14 };
    const tags = [_]Register{ .{ .left = &first, .right = &first }, .{ .left = &u, .right = &v }, reg(1, 1) };
    var row = try p.row(a, &.{1}, &tags, 2);
    defer row.deinit();
    try std.testing.expectEqualSlices(usize, &.{7}, row.input);
    try std.testing.expectEqualSlices(i128, &.{ -1, 1 }, row.weights);
    var x = try Tensor(Q).init(a, p.dims);
    defer x.deinit();
    var y = try x.clone(a);
    defer y.deinit();
    x.data[7] = try Q.init(5, 8);
    y.data[7] = Q.one;
    try std.testing.expectEqual(try Q.init(3, 8), try row.apply(Q, &.{ x, y }));
}

/// Symbolic thresholds for the grid proof. These do not require 2^(m²)
/// or a binomial coefficient to fit in a machine word.
pub const Schedule = struct {
    m: u32,
    min_scale: u128,

    pub fn choose(legs: usize, rate: Q, diameter: Q, width: Q, epsilon: Q) !Schedule {
        for ([_]Q{ rate, diameter, width, epsilon }) |x| {
            try valid(x);
            if (x.num < 0) return error.InvalidParameter;
        }
        if (epsilon.num == 0 or width.order(diameter) == .lt) return error.InvalidParameter;
        const L = try (try diameter.mul(Q.int(2))).add(width);
        const ratio = try L.div(epsilon);
        const per = try (try ratio.mul(Q.int(4))).mul(rate);
        const m = math.cast(u32, @as(u128, @intCast(@divFloor(per.num, per.den))) + 1) orelse return error.Overflow;
        const fixed = try (try ratio.mul(Q.int(@as(i128, legs) * 2))).mul(Q.int(@as(i128, m) + 1));
        const n = @as(u128, @intCast(@divFloor(fixed.num, fixed.den))) + 1;
        return .{ .m = m, .min_scale = n };
    }
    pub fn blockBits(s: Schedule) u64 {
        return @as(u64, s.m) * s.m;
    }
    pub fn explicit(s: Schedule) !Grid {
        return Grid.init(math.cast(u8, s.m) orelse return error.InvalidGrid);
    }
};

test "symbolic thresholds survive large precision demands" {
    const s = try Schedule.choose(3, Q.int(4), Q.int(3), Q.int(5), try Q.init(1, 4));
    try std.testing.expectEqual(705, s.m);
    try std.testing.expectEqual(497025, s.blockBits());
    try std.testing.expectEqual(186385, s.min_scale);
    try std.testing.expectError(error.InvalidGrid, s.explicit());
    try std.testing.expectError(error.Overflow, Schedule.choose(1, Q.int(math.maxInt(i128)), Q.zero, Q.one, Q.one));
}
