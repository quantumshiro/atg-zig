//! Port moves used in the OpenAI proof. A word is a vector of n
//! symbols of b bits. Its neighbors differ in at most m symbols.
//! Zero translations are local. The packed graph removes them and
//! pads its degree by repeating nonzero translations.
const std = @import("std");
const math = std.math;
const comb = @import("combinatorics.zig");
const Q = @import("algebra.zig").Rational;
const digits = @bitSizeOf(usize);

pub const Shape = struct {
    /// The logarithms in this type are exact binary exponents.
    symbol_bits: usize,
    symbols: usize,
    port_bits: usize,
    /// An upper bound for log₂ of the degree, including the zero step.
    degree_bits: usize,
    weight: usize,

    /// b = 2r, n = bm, (n+bm)r = bn. This works even when a single
    /// port name is too large for a machine word.
    pub fn init(r: usize, m: usize) !Shape {
        if (r == 0 or m == 0) return error.InvalidParameter;
        const b = try math.mul(usize, 2, r);
        const n = try math.mul(usize, b, m);
        return .{ .symbol_bits = b, .symbols = n, .port_bits = try math.mul(usize, b, n), .degree_bits = try math.mul(usize, 2, n), .weight = m };
    }

    fn valid(s: Shape) !void {
        if (!std.meta.eql(s, try init(s.symbol_bits / 2, s.weight))) return error.InvalidShape;
    }

    /// Bits of a single port name in symbol-major order.
    pub fn cost(s: Shape, mask: []const u1) !usize {
        try s.valid();
        if (mask.len != s.port_bits) return error.InvalidLength;
        var count: usize = 0;
        for (0..s.symbols) |i| {
            const start = i * s.symbol_bits;
            count += @intFromBool(std.mem.indexOfScalar(u1, mask[start..][0..s.symbol_bits], 1) != null);
        }
        return count;
    }

    /// Apply a reversible translation in place. Do not overlap the buffers.
    pub fn apply(s: Shape, port: []u1, mask: []const u1) !void {
        if (port.len != s.port_bits) return error.InvalidLength;
        if (try s.cost(mask) > s.weight) return error.InvalidDirection;
        for (port, mask) |*v, t| v.* ^= t;
    }

    /// One of b moves on a canonical route, touching m consecutive symbols.
    /// The output buffer must be disjoint from the inputs.
    pub fn move(s: Shape, x: []const u1, y: []const u1, i: usize, mask: []u1) !void {
        try s.valid();
        if (x.len != s.port_bits or y.len != s.port_bits or mask.len != s.port_bits) return error.InvalidLength;
        if (i >= s.symbol_bits) return error.InvalidIndex;
        @memset(mask, 0);
        for (i * s.symbols..(i + 1) * s.symbols) |j| mask[j] = x[j] ^ y[j];
    }

    pub fn graph(s: Shape) !Graph {
        try s.valid();
        if (s.port_bits >= digits) return error.Overflow;
        const alpha = power(s.symbol_bits) - 1;
        var count: usize = 0;
        var values: usize = 1;
        for (1..s.weight + 1) |i| {
            values *= alpha;
            count += values * try comb.binomial(s.symbols, i);
        }
        return .{ .shape = s, .vertices = power(s.port_bits), .unique = count, .degree = try math.ceilPowerOfTwo(usize, count) };
    }
};

fn power(bits: usize) usize {
    return @as(usize, 1) << @intCast(bits);
}

pub const Graph = struct {
    shape: Shape,
    vertices: usize,
    unique: usize,
    degree: usize,

    /// Directions are grouped by weight, then lexicographic support,
    /// then the base-(2^b-1) word of the nonzero symbol values minus 1.
    pub fn shift(g: Graph, i: usize) !usize {
        if (i >= g.degree) return error.InvalidIndex;
        const s = g.shape;
        const alpha = power(s.symbol_bits) - 1;
        var ordinal = i % g.unique;
        var values: usize = 1;
        for (1..s.weight + 1) |k| {
            values *= alpha;
            const size = values * try comb.binomial(s.symbols, k);
            if (ordinal >= size) {
                ordinal -= size;
                continue;
            }
            var selected: [digits]usize = undefined;
            try comb.subset(s.symbols, ordinal / values, selected[0..k]);
            var code = ordinal % values;
            var answer: usize = 0;
            for (selected[0..k]) |symbol| {
                answer |= (1 + code % alpha) << @intCast(symbol * s.symbol_bits);
                code /= alpha;
            }
            return answer;
        }
        return error.InvalidShape;
    }

    pub fn index(g: Graph, mask: usize) !usize {
        if (mask == 0 or mask >= g.vertices) return error.InvalidDirection;
        const s = g.shape;
        const alpha = power(s.symbol_bits) - 1;
        var selected: [digits]usize = undefined;
        var weight: usize = 0;
        var values: usize = 1;
        var code: usize = 0;
        var earlier: usize = 0;
        for (0..s.symbols) |j| {
            const v = (mask >> @intCast(j * s.symbol_bits)) & alpha;
            if (v == 0) continue;
            if (weight == s.weight) return error.InvalidDirection;
            if (weight > 0) earlier += values * try comb.binomial(s.symbols, weight);
            selected[weight] = j;
            weight += 1;
            code += (v - 1) * values;
            values *= alpha;
        }
        return earlier + values * try comb.subsetIndex(s.symbols, selected[0..weight]) + code;
    }

    pub fn step(g: Graph, x: usize, i: usize) !usize {
        if (x >= g.vertices) return error.InvalidVertex;
        return x ^ try g.shift(i);
    }

    /// The first slot implementing the i-th move, or null for a local tie.
    pub fn route(g: Graph, x: usize, y: usize, i: usize) !?usize {
        if (x >= g.vertices or y >= g.vertices) return error.InvalidVertex;
        if (i >= g.shape.symbol_bits) return error.InvalidIndex;
        const n = g.shape.symbols;
        const mask = (x ^ y) & ((power(n) - 1) << @intCast(i * n));
        return if (mask == 0) null else try g.index(mask);
    }

    /// Each nonzero chunk shift occurs in just one chunk. Fixing the
    /// current vertex fixes the destination on all earlier chunks and
    /// the source on the current and later chunks. Fixing the shift
    /// fixes the destination on the current chunk as well.
    pub fn congestion(g: Graph) usize {
        return g.vertices / power(g.shape.symbols);
    }

    /// Finite comparison via a b-step path. This does not require cube
    /// exclusion. The coefficient can grow with the graph.
    pub fn gamma(g: Graph) !Q {
        return Q.init(@as(i128, g.shape.symbol_bits) * g.degree, power(g.shape.symbols));
    }
};

const expect = std.testing;
test "all directed paths saturate precisely the used slots on the 16-port graph" {
    const g = try (try Shape.init(1, 1)).graph();
    try expect.expectEqual(16, g.vertices);
    try expect.expectEqual(6, g.unique);
    try expect.expectEqual(8, g.degree);
    var traffic = [_][8]usize{.{0} ** 8} ** 16;
    for (0..g.vertices) |x| {
        for (0..g.degree) |i| {
            const y = try g.step(x, i);
            try expect.expect(x != y);
            try expect.expectEqual(x, try g.step(y, i));
        }
        for (0..g.vertices) |y| {
            var z = x;
            for (0..g.shape.symbol_bits) |j| {
                if (try g.route(x, y, j)) |i| {
                    traffic[z][i] += 1;
                    z = try g.step(z, i);
                }
            }
            try expect.expectEqual(y, z);
        }
    }
    for (traffic) |row| for (row, 0..) |value, i| {
        try expect.expectEqual(if (i < g.unique) g.congestion() else 0, value);
    };
    try expect.expect((try g.gamma()).eql(Q.int(4)));
}

test "multiple nonzero symbols, dense direction numbers and padding" {
    const g = try (try Shape.init(2, 2)).graph();
    try expect.expectEqual(6420, g.unique);
    try expect.expectEqual(8192, g.degree);
    for (0..g.degree) |i| {
        const mask = try g.shift(i);
        try expect.expectEqual(i % g.unique, try g.index(mask));
    }
    try expect.expectError(error.InvalidDirection, g.index(0));
    try expect.expectError(error.InvalidDirection, g.index(0x111));
    try expect.expectError(error.InvalidIndex, g.shift(g.degree));
    try expect.expectError(error.InvalidVertex, g.route(g.vertices, 0, 0));
}

test "routes on 1024-bit addresses never materialize the graph" {
    const s = try Shape.init(4, 16);
    try expect.expectEqual(s.port_bits, s.degree_bits * 4);
    try expect.expectError(error.Overflow, s.graph());
    var src: [1024]u1 = @splat(0);
    var dest: [1024]u1 = undefined;
    for (&dest, 0..) |*d, i| d.* = @intFromBool(i % 7 == 1);
    var mask: [1024]u1 = undefined;
    for (0..s.symbol_bits) |j| {
        try s.move(&src, &dest, j, &mask);
        try expect.expectEqual(16, try s.cost(&mask));
        try s.apply(&src, &mask);
    }
    try expect.expectEqualSlices(u1, &dest, &src);
    @memset(&mask, 1);
    try expect.expectError(error.InvalidDirection, s.apply(&src, &mask));
    try expect.expectEqualSlices(u1, &dest, &src);
    try expect.expectError(error.InvalidParameter, Shape.init(0, 1));
    try expect.expectError(error.Overflow, Shape.init(math.maxInt(usize), 1));
}

/// Quantitative schedule from a uniform gap on squared cube distances.
/// A field contains k^depth · 2^padding symbols. There are b fields
/// and b bits per symbol. Only exponents are stored.
pub const Schedule = struct {
    axes: usize,
    gap_bits: u64,
    symbol_bits: usize,
    period: u128,
    depth: u128,
    padding: u128,

    /// Assume every modular price on the axis cube differs in some
    /// squared distance by more than 2^(-gap_bits). The vertices are
    /// words of n=b·k^depth·2^padding symbols and b=2r.
    pub fn init(k: usize, gap_bits: u64, r: usize) !Schedule {
        if (k < 2 or r == 0) return error.InvalidParameter;
        if (gap_bits >= 128) return error.Overflow;
        const b = try math.mul(usize, 2, r);
        const h: u128 = math.log2_int_ceil(usize, b);
        return sizes(k, gap_bits, b, h);
    }
    fn sizes(k: usize, gap_bits: u64, b: usize, h: u128) !Schedule {
        if (k < 2) return error.InvalidParameter;
        if (gap_bits >= 128) return error.Overflow;
        const q = try math.mul(u128, 2 * @as(u128, k), @as(u128, 1) << @intCast(gap_bits));
        const depth = try math.mul(u128, q, 4 * h);
        const t = @as(u128, gap_bits) + 1 + 2 * @as(u128, k);
        const e = try math.add(u128, t, try math.mul(u128, depth, math.log2_int_ceil(usize, k)));
        const l = try math.add(u128, 11 + 16 * h, try math.mul(u128, 4, e));
        return .{ .axes = k, .gap_bits = gap_bits, .symbol_bits = b, .period = q, .depth = depth, .padding = l };
    }

    pub const Digit = struct {
        index: u128,
        value: usize,
    };

    /// One bit of one port address. Within the field, a symbol is
    /// numbered by (high,low). High has depth digits in base k and
    /// low has padding binary digits. Missing digits are zero. This
    /// reaches every coordinate without constructing the full word.
    pub const Address = struct {
        field: usize,
        high: []const Digit = &.{},
        low: []const u128 = &.{},
        bit: usize,

        pub fn valid(c: Address, s: Schedule) bool {
            if (c.field >= s.symbol_bits or c.bit >= s.symbol_bits) return false;
            for (c.high, 0..) |v, i| {
                if (v.index >= s.depth or v.value == 0 or v.value >= s.axes) return false;
                if (i > 0 and c.high[i - 1].index >= v.index) return false;
            }
            for (c.low, 0..) |v, i| {
                if (v >= s.padding or (i > 0 and c.low[i - 1] >= v)) return false;
            }
            return true;
        }
    };

    /// XOR displacement at one bit of step i. The same displacement
    /// undoes the step. Only one field is active in any step.
    pub fn maskBit(s: Schedule, c: Address, i: usize, source: u1, target: u1) !u1 {
        if (!c.valid(s) or i >= s.symbol_bits) return error.InvalidIndex;
        return if (c.field == i) source ^ target else 0;
    }

    /// Value of a bit after the first i steps of the canonical route.
    pub fn at(s: Schedule, c: Address, i: usize, source: u1, target: u1) !u1 {
        if (!c.valid(s) or i > s.symbol_bits) return error.InvalidIndex;
        return if (c.field < i) target else source;
    }
};

test "symbolic ports at the far end of the cube exclusion schedule" {
    const s = try Schedule.init(2, 2, 1);
    try expect.expectEqual(16, s.period);
    try expect.expectEqual(64, s.depth);
    try expect.expectEqual(311, s.padding);
    const a = Schedule.Address{ .field = 1, .bit = 1, .high = &.{.{ .index = 63, .value = 1 }}, .low = &.{ 0, 310 } };
    try expect.expect(a.valid(s));
    const bad = Schedule.Address{ .field = 0, .bit = 0, .low = &.{311} };
    try expect.expectError(error.InvalidIndex, s.at(bad, 0, 0, 1));
    const c = try Schedule.init(3, 3, 3);
    try expect.expectEqual(576, c.depth);
    try expect.expectEqual(4707, c.padding);
    for (0..c.symbol_bits) |field| {
        const coordinate = Schedule.Address{ .field = field, .bit = 0, .high = &.{.{ .index = c.depth - 1, .value = 2 }}, .low = &.{c.padding - 1} };
        var x: u1 = 0;
        for (0..c.symbol_bits) |i| {
            x ^= try c.maskBit(coordinate, i, 0, 1);
            try expect.expectEqual(x, try c.at(coordinate, i + 1, 0, 1));
        }
        try expect.expectEqual(1, x);
    }
    try expect.expectError(error.InvalidParameter, Schedule.init(1, 5, 1));
    try expect.expectError(error.Overflow, Schedule.init(3, 127, 1));
}

/// A sufficient schedule for the OpenAI geometric cycle. The final
/// phase refreshes the degree. B = 5·2^symbol_shift is too large for
/// a machine integer, so it is kept in factored form throughout.
pub const Cycle = struct {
    pub const shrinks: usize = 14_000_000;
    axes: usize,
    gap_bits: u64,
    period: u128,
    depth: u128,
    padding: u128,
    symbol_shift: u128,

    pub fn init(k: usize, gap_bits: u64) !Cycle {
        const shift_amount = 2 * shrinks + 3;
        const size = try Schedule.sizes(k, gap_bits, 1, shift_amount + 3);
        return .{ .axes = k, .gap_bits = gap_bits, .period = size.period, .depth = size.depth, .padding = size.padding, .symbol_shift = shift_amount };
    }

    pub const Phase = struct {
        next: usize,
        refresh: bool,
        factor: Q,
    };
    pub fn phase(i: usize) !Phase {
        if (i > shrinks) return error.InvalidIndex;
        return if (i == shrinks) .{ .next = 0, .refresh = true, .factor = try Q.init(1, 4) } else .{ .next = i + 1, .refresh = false, .factor = Q.one };
    }

    /// An ordinal below 5·2^symbol_shift. Low is a strictly increasing
    /// list of occupied bit positions, high is the leading digit.
    pub const Ordinal = struct {
        high: u3 = 0,
        low: []const u128 = &.{},
        pub fn valid(x: Ordinal, c: Cycle) bool {
            if (x.high >= 5) return false;
            for (x.low, 0..) |n, i| if (n >= c.symbol_shift or (i > 0 and x.low[i - 1] >= n)) return false;
            return true;
        }
        pub fn order(x: Ordinal, y: Ordinal) math.Order {
            if (x.high != y.high) return math.order(x.high, y.high);
            for (0..@min(x.low.len, y.low.len)) |i| {
                const a = x.low[x.low.len - 1 - i];
                const b = y.low[y.low.len - 1 - i];
                if (a != b) return math.order(a, b);
            }
            return math.order(x.low.len, y.low.len);
        }
    };

    pub const Address = struct {
        field: Ordinal,
        high: []const Schedule.Digit = &.{},
        low: []const u128 = &.{},
        bit: Ordinal,
        pub fn valid(x: Address, c: Cycle) bool {
            if (!x.field.valid(c) or !x.bit.valid(c)) return false;
            const offset = Schedule.Address{ .field = 0, .bit = 0, .high = x.high, .low = x.low };
            return offset.valid(.{ .axes = c.axes, .gap_bits = c.gap_bits, .symbol_bits = 1, .depth = c.depth, .period = c.period, .padding = c.padding });
        }
    };

    /// Compute the bit before, during and after a route step. No other
    /// bit of either port address needs to be read.
    pub fn route(c: Cycle, x: Address, step_id: Ordinal, src: u1, dst: u1) !struct { before: u1, mask: u1, after: u1 } {
        if (!x.valid(c) or !step_id.valid(c)) return error.InvalidIndex;
        const cmp = x.field.order(step_id);
        const before = if (cmp == .lt) dst else src;
        const mask = if (cmp == .eq) src ^ dst else 0;
        return .{ .before = before, .mask = mask, .after = before ^ mask };
    }
};

test "random access into the full feedback cycle and a remote port bit" {
    const c = try Cycle.init(3, 4);
    try expect.expectEqual(28_000_003, c.symbol_shift);
    try expect.expectEqual(10_752_002_304, c.depth);
    try expect.expectEqual(86_464_018_583, c.padding);
    const phase = try Cycle.phase(Cycle.shrinks);
    try expect.expect(phase.refresh);
    try expect.expectEqual(0, phase.next);
    try expect.expect(phase.factor.eql(try Q.init(1, 4)));
    const coords = Cycle.Address{
        .field = .{ .high = 4, .low = &.{ 2, c.symbol_shift - 1 } },
        .high = &.{.{ .index = c.depth - 1, .value = 2 }},
        .low = &.{c.padding - 1},
        .bit = .{ .high = 4, .low = &.{c.symbol_shift - 1} },
    };
    const before = try c.route(coords, .{ .high = 4, .low = &.{ 1, c.symbol_shift - 1 } }, 0, 1);
    const on = try c.route(coords, coords.field, 0, 1);
    const after = try c.route(coords, .{ .high = 4, .low = &.{ 3, c.symbol_shift - 1 } }, 0, 1);
    try expect.expectEqual(0, before.after);
    try expect.expectEqual(1, on.mask);
    try expect.expectEqual(1, after.before);
    try expect.expectError(error.InvalidIndex, c.route(coords, .{ .high = 5 }, 0, 1));
}
