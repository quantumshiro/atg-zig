//! Fixed-degree ports for §10. The exact family uses a binary product,
//! two reversible coordinate operations and a lazy walk on each level.
//! All logarithms are binary. See AtgCheck.Family for the conditional bound.
const std = @import("std");
const math = std.math;
const testing = std.testing;
const digits = @bitSizeOf(usize);

/// The exact nonnegative integer coefficient * 2^shift + offset.
/// Among the calibrated sizes, even shift can exceed 64 bits.
pub const Affine = struct {
    coefficient: u256,
    shift: u128,
    offset: i128 = 0,

    pub fn valid(x: Affine) bool {
        if (x.offset >= 0) return true;
        if (x.coefficient == 0) return false;
        return x.shift >= 128 or @as(u384, x.coefficient) << @intCast(x.shift) >= @abs(x.offset);
    }

    pub fn bit(x: Affine, i: u128) !u1 {
        if (!x.valid()) return error.InvalidSize;
        if (i < x.shift) {
            if (i >= 128) return @intFromBool(x.offset < 0);
            return @truncate(@as(u128, @bitCast(x.offset)) >> @intCast(i));
        }
        const j = i - x.shift;
        if (j >= 257) return 0;
        const hi: i259 = if (x.shift >= 128) @as(i259, x.coefficient) - @as(i259, @intFromBool(x.offset < 0)) else @as(i259, x.coefficient) + (@as(i259, x.offset) >> @intCast(x.shift));
        return @truncate(@as(u259, @intCast(hi)) >> @intCast(j));
    }

    pub fn small(x: Affine) !usize {
        if (!x.valid()) return error.InvalidSize;
        if (x.coefficient == 0) return math.cast(usize, x.offset) orelse error.Overflow;
        if (x.shift >= 128) return error.Overflow;
        const v = (@as(i386, x.coefficient) << @intCast(x.shift)) + x.offset;
        return math.cast(usize, v) orelse error.Overflow;
    }
};

/// Exact width in bits, factor * 2^shift + offset.
pub const Width = struct {
    factor: Affine,
    shift: Affine,
    offset: i128 = 0,

    pub fn small(x: Width) !usize {
        const c = try x.factor.small();
        if (c == 0) return (Affine{ .coefficient = 0, .shift = 0, .offset = x.offset }).small();
        return (Affine{ .coefficient = c, .shift = try x.shift.small(), .offset = x.offset }).small();
    }
};

pub const Sizes = struct {
    leaf: Affine,
    inside: Affine,
    degree: Affine,
    bound: Affine,
    steps_log: Affine,
    port: Width,
    padding: Width,
    vertex: Width,
};

/// k is the dimension of the excluded cube. The squared tolerance is
/// 2^(-g). These parameters record a hypothesis, they do not test it.
pub const Parameters = struct {
    axes: u64,
    gap_bits: u64,
    depth: u128,
    copies_log: u128,
    levels_log: u128,

    pub fn init(k: u64, g: u64) !Parameters {
        if (k < 2) return error.InvalidDimension;
        const t = 7 + 4 * @as(u128, k) + g;
        const l = 2 * t + 3;
        return .{ .axes = k, .gap_bits = g, .depth = t, .copies_log = l, .levels_log = 2 * t + 1 + k + l + 2 + 14 };
    }

    pub fn validate(p: Parameters) !void {
        if (!std.meta.eql(p, try init(p.axes, p.gap_bits))) return error.InvalidParameters;
    }

    fn affine(p: Parameters, c: u256, offset: i128) Affine {
        return .{ .coefficient = c, .shift = p.levels_log, .offset = offset };
    }

    /// At m replacements, degree and bound remain unchanged. Their
    /// fields are log₂ of the respective quantities. The path uses
    /// 2^steps_log letters of inside+2 bits plus one orientation bit.
    pub fn sizes(p: Parameters, m: u64) !Sizes {
        try p.validate();
        const k: u256 = p.axes;
        const l: u256 = p.copies_log;
        const r = 2 * k + l;
        const d = 3 * k + 2 * l;
        const steps = p.affine(k, -2);
        const leaf = p.affine(r, 2);
        const width = p.affine(k, 0);
        // Factor out 2^(ks-2) to keep the path padding exact.
        return .{
            .leaf = leaf,
            .inside = p.affine(d, 2),
            .degree = p.affine(d, 4),
            .bound = p.affine(k, 4),
            .steps_log = steps,
            .port = .{ .factor = leaf, .shift = width },
            .padding = .{ .factor = p.affine(4 * r - d, 4), .shift = steps, .offset = -1 },
            .vertex = .{ .factor = p.affine(r * m, @intCast(2 * @as(i128, m))), .shift = width, .offset = 1 },
        };
    }
};

test "signed offsets, long carries, and the exact schedule" {
    for (0..10) |i| {
        for ([_]i64{ -3, 0, 7 }) |j| {
            const x = Affine{ .coefficient = 37, .shift = i, .offset = j };
            const v = try x.small();
            for (0..25) |bit| try testing.expectEqual(@as(u1, @truncate(v >> @intCast(bit))), try x.bit(bit));
        }
    }
    const bad = Affine{ .coefficient = 1, .shift = 1, .offset = -3 };
    try testing.expectError(error.InvalidSize, bad.bit(0));
    const p = try Parameters.init(2, 0);
    try testing.expectEqual(15, p.depth);
    try testing.expectEqual(33, p.copies_log);
    try testing.expectEqual(82, p.levels_log);
    const z = try p.sizes(7);
    try testing.expectEqual(72, z.degree.coefficient);
    try testing.expectEqual(1, try z.steps_log.bit(82));
    try testing.expectEqual(0, try z.steps_log.bit(83));
    try testing.expectEqual(1, try z.bound.bit(83));
    try testing.expectEqual(76, z.padding.factor.coefficient);
    try testing.expectError(error.Overflow, z.port.small());
    const max = try Parameters.init(math.maxInt(u64), math.maxInt(u64));
    const huge = try max.sizes(math.maxInt(u64));
    try testing.expectEqual(1, try huge.steps_log.bit(max.levels_log - 1));
    try testing.expectEqual(1, try huge.bound.bit(max.levels_log + 63));
    try testing.expectEqual(0, try huge.bound.bit(max.levels_log + 64));
}

/// Slice representation for a finite sparse power. Indices within
/// a coordinate or multiplicity field are little-endian. Levels are
/// stored from root to leaf. The scratch coordinate is k.
pub const Power = struct {
    axes: usize,
    copies_log: usize,
    levels: usize,
    leaf_bits: usize,
    vertex_bits: usize,
    label_bits: usize,

    pub fn init(k: usize, l: usize, s: usize, r: usize) !Power {
        if (k == 0 or l == 0 or r == 0) return error.InvalidDimension;
        const bits = try math.mul(usize, k, s);
        if (bits >= digits) return error.Overflow;
        const v = try math.mul(usize, r, @as(usize, 1) << @intCast(bits));
        const d = try math.add(usize, r, try math.mul(usize, s, try math.add(usize, k, l)));
        return .{ .axes = k, .copies_log = l, .levels = s, .leaf_bits = r, .vertex_bits = v, .label_bits = d };
    }

    pub fn validate(h: Power) !void {
        if (!std.meta.eql(h, try init(h.axes, h.copies_log, h.levels, h.leaf_bits))) return error.InvalidShape;
    }

    pub fn apply(h: Power, x: []u1, label: []const u1) !void {
        try h.validate();
        if (x.len != h.vertex_bits or label.len != h.label_bits) return error.InvalidLength;
        if (intersect(u1, x, u1, label)) return error.AliasedBuffers;
        h.run(x, label);
    }

    fn run(h: Power, x: []u1, label: []const u1) void {
        var v = x;
        var key = label;
        for (0..h.levels) |_| {
            const block = v.len >> @intCast(h.axes);
            var i: usize = 0;
            for (key[0..h.axes], 0..) |b, j| i |= @as(usize, b) << @intCast(j);
            const kind = key[h.axes..][0..h.copies_log];
            const dest = v[i * block ..][0..block];
            if (std.mem.indexOfScalar(u1, kind[1..], 0) == null) {
                if (i == h.axes) return;
                const src = v[h.axes * block ..][0..block];
                if (kind[0] == 1) {
                    for (dest, src) |*a, *b| std.mem.swap(u1, a, b);
                } else {
                    for (dest, src) |*a, b| a.* ^= b;
                }
                return;
            }
            v = dest;
            key = key[h.axes + h.copies_log ..];
        }
        for (v, key) |*a, b| a.* ^= b;
    }
};

fn intersect(comptime A: type, x: []const A, comptime B: type, y: []const B) bool {
    if (x.len == 0 or y.len == 0) return false;
    const a = @intFromPtr(x.ptr);
    const b = @intFromPtr(y.ptr);
    return if (a < b) b - a < x.len * @sizeOf(A) else a - b < y.len * @sizeOf(B);
}

test "leaf lifts, shear, exchange and scratch identity" {
    const h = try Power.init(2, 3, 1, 2);
    var x = [_]u1{ 0, 0, 1, 0, 1, 1, 1, 0 };
    const before = x;
    const leaf = [_]u1{ 1, 0, 0, 0, 1, 1, 1 };
    const swap = [_]u1{ 1, 0, 1, 1, 1, 0, 0 };
    const shear = [_]u1{ 1, 0, 0, 1, 1, 1, 0 };
    try h.apply(&x, &leaf);
    try testing.expectEqualSlices(u1, &.{ 0, 0, 0, 1, 1, 1, 1, 0 }, &x);
    try h.apply(&x, &leaf);
    try h.apply(&x, &swap);
    try testing.expectEqualSlices(u1, &.{ 0, 0, 1, 1, 1, 0, 1, 0 }, &x);
    try h.apply(&x, &swap);
    try h.apply(&x, &shear);
    try testing.expectEqualSlices(u1, &.{ 0, 0, 0, 1, 1, 1, 1, 0 }, &x);
    try h.apply(&x, &shear);
    try h.apply(&x, &.{ 0, 1, 0, 1, 1, 1, 1 });
    try testing.expectEqual(before, x);
    try testing.expectError(error.AliasedBuffers, h.apply(&x, x[0..7]));
    try testing.expectError(error.Overflow, Power.init(2, 3, 100, 1));
}

/// Dense replay at user-chosen finite sizes. The exact gap theorem
/// applies only under its hypotheses on the sparse graph and walk
/// length. A small test instance need not have that expansion.
pub const Graph = struct {
    power: Power,
    steps: usize,
    layers: usize,
    vertex_bits: usize,
    label_bits: usize,
    padding: usize,

    pub fn init(h: Power, steps: usize, layers: usize) !Graph {
        try h.validate();
        if (steps == 0) return error.InvalidLength;
        const d = try math.add(usize, h.label_bits, 2);
        const used = try math.add(usize, try math.mul(usize, steps, d), 1);
        if (used > h.vertex_bits) return error.InsufficientSpace;
        const bits = try math.add(usize, 1, try math.mul(usize, h.vertex_bits, layers));
        return .{ .power = h, .steps = steps, .layers = layers, .vertex_bits = bits, .label_bits = d, .padding = h.vertex_bits - used };
    }

    pub fn validate(g: Graph) !void {
        if (!std.meta.eql(g, try init(g.power, g.steps, g.layers))) return error.InvalidShape;
    }

    /// Flip the cover bit, then optionally take an internal or matching
    /// edge. The remaining vertex fields are ports, newest first. Each
    /// ticket stores its direction bit, the path letters, then padding.
    /// The stack needs one word per layer. The three buffers must be
    /// disjoint. All argument checks precede the first write.
    pub fn step(g: Graph, x: []u1, key: []const u1, stack: []usize) !void {
        try g.validate();
        if (x.len != g.vertex_bits or key.len != g.label_bits or stack.len < g.layers) return error.InvalidLength;
        if (intersect(u1, x, u1, key) or intersect(u1, x, usize, stack) or intersect(u1, key, usize, stack)) return error.AliasedBuffers;
        x[0] ^= 1;
        if (key[0] == 1 or g.layers == 0) return;
        const width = g.power.vertex_bits;
        const ports = x[1..];
        if (key[1] == 0) return g.power.run(ports[0..width], key[2..]);
        var i: usize = 0;
        stack[0] = 0;
        while (true) {
            const port = ports[i * width ..][0..width];
            if (stack[i] == g.steps or i + 1 == g.layers) {
                port[0] ^= 1;
                if (i == 0) break;
                i -= 1;
                continue;
            }
            // An inverse step reverses the order of the same involutions.
            const j = if (port[0] == 1) stack[i] else g.steps - 1 - stack[i];
            stack[i] += 1;
            const letter = port[1 + j * g.label_bits ..][0..g.label_bits];
            if (letter[0] == 0) continue;
            if (letter[1] == 0) {
                g.power.run(ports[(i + 1) * width ..][0..width], letter[2..]);
            } else {
                i += 1;
                stack[i] = 0;
            }
        }
    }

    /// A packed endpoint for small graphs. No table of edges is stored.
    pub fn neighbor(g: Graph, x: usize, key: usize) !usize {
        try g.validate();
        if (g.vertex_bits > digits or g.label_bits > digits) return error.Overflow;
        if ((g.vertex_bits < digits and x >> @intCast(g.vertex_bits) != 0) or (g.label_bits < digits and key >> @intCast(g.label_bits) != 0)) return error.InvalidIndex;
        var vertex: [digits]u1 = undefined;
        var label: [digits]u1 = undefined;
        var stack: [digits]usize = undefined;
        const v = vertex[0..g.vertex_bits];
        const a = label[0..g.label_bits];
        unpack(v, x);
        unpack(a, key);
        try g.step(v, a, &stack);
        var y: usize = 0;
        for (v, 0..) |b, i| y |= @as(usize, b) << @intCast(i);
        return y;
    }
};

fn unpack(dst: []u1, src: usize) void {
    for (dst, 0..) |*b, i| b.* = @truncate(src >> @intCast(i));
}

test "every incidence of a two-cloud cover is reciprocal and loopless" {
    const g = try Graph.init(try Power.init(2, 1, 1, 2), 1, 1);
    try testing.expectEqual(9, g.vertex_bits);
    try testing.expectEqual(7, g.label_bits);
    for (0..512) |x| for (0..128) |a| {
        const y = try g.neighbor(x, a);
        try testing.expect(y != x);
        try testing.expectEqual(x, try g.neighbor(y, a));
    };
    try testing.expectError(error.InvalidIndex, g.neighbor(512, 1));
    try testing.expectError(error.InvalidIndex, g.neighbor(0, 128));
}

test "noncommuting letters, nested matchings, arbitrary padding and reverse walks" {
    const h = try Power.init(2, 2, 2, 2);
    const g = try Graph.init(h, 2, 7);
    try testing.expectEqual(7, g.padding);
    var v: [225]u1 = undefined;
    var a: [12]u1 = undefined;
    var stack: [7]usize = undefined;
    var prng = std.Random.DefaultPrng.init(234);
    const random = prng.random();
    for (0..2000) |i| {
        for (&v) |*b| b.* = random.int(u1);
        for (&a) |*b| b.* = random.int(u1);
        a[0] = 0;
        if (i < 1800) a[1] = 1;
        const old = v;
        try g.step(&v, &a, &stack);
        try testing.expect(v[0] != old[0]);
        if (a[1] == 1) try testing.expectEqualSlices(u1, old[2..33], v[2..33]);
        try g.step(&v, &a, &stack);
        try testing.expectEqual(old, v);
    }
    const before = v;
    try testing.expectError(error.InvalidLength, g.step(&v, &a, stack[0..6]));
    try testing.expectError(error.InsufficientSpace, Graph.init(h, 3, 1));
    try testing.expectEqual(before, v);
}

/// Binary logarithm of a degree after a fixed number of shrinks.
/// Compute only small values explicitly. Each iteration consumes
/// 2*(2^u)+1+u bits of lane index, starting at log-degree u.
pub const Growth = struct {
    seed: Affine,
    iterations: Affine,

    pub fn next(u: usize) !usize {
        if (u >= digits - 1) return error.Overflow;
        return math.add(usize, 9 + 2 * u, @as(usize, 2) << @intCast(u));
    }

    pub fn small(g: Growth) !usize {
        var u = try g.seed.small();
        var n = try g.iterations.small();
        while (n > 0) : (n -= 1) u = try next(u);
        return u;
    }
};

/// A complete §10 degree schedule. The target exponent U is also
/// the layer count in the family, so the final port address has
/// 1+U*v bits. The last shrink uses scale 2^(1+U*(v-1)).
pub const Block = struct {
    parameters: Parameters,
    target: Growth,
    family_width: Width,
    /// Logarithms of the two metric constants J and J' at refresh.
    metric: Affine,
    slack: Affine,

    pub fn init(p: Parameters) !Block {
        const z = try p.sizes(1);
        return .{
            .parameters = p,
            .target = .{ .seed = p.affine(z.degree.coefficient, 5), .iterations = p.affine(64 * (z.degree.coefficient + z.bound.coefficient), 960) },
            .family_width = z.port,
            .metric = p.affine(p.axes, 6),
            .slack = p.affine(p.axes, 7),
        };
    }

    pub fn validate(b: Block) !void {
        if (!std.meta.eql(b, try init(b.parameters))) return error.InvalidSchedule;
    }

    /// A factor of 2^extra_log over the minimum subdivisions. These
    /// expressions work for any finite family width and layer count.
    pub fn alignment(v: usize, u: usize) !struct { order_log: usize, extra_log: usize } {
        if (v == 0 or u == 0) return error.InvalidDimension;
        const k = try math.add(usize, try math.mul(usize, v, u), 1);
        return .{ .order_log = k, .extra_log = k - u };
    }
};

test "the refresh order covers the last shrink with uniform slot multiplicity" {
    const b = try Block.init(try Parameters.init(3, 4));
    try b.validate();
    try testing.expectEqual(5, b.target.seed.offset);
    try testing.expectEqual(7040, b.target.iterations.coefficient);
    try testing.expectEqual(960, b.target.iterations.offset);
    try testing.expectEqual(6, b.metric.offset);
    try testing.expectEqual(7, b.slack.offset);
    try testing.expectError(error.Overflow, b.target.small());
    const u = try Growth.next(1);
    try testing.expectEqual(15, u);
    const r = try Block.alignment(2, u);
    try testing.expectEqual(31, r.order_log);
    try testing.expectEqual(16, r.extra_log);
    try testing.expectEqual(r.order_log, u + r.extra_log);
    try testing.expectError(error.Overflow, Block.alignment(math.maxInt(usize), 2));
    try testing.expectError(error.InvalidDimension, Block.alignment(0, 1));
}
