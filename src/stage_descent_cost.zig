//! Finite price certificates for discarded tensors. Each rail slice
//! is a signed dyadic sum of rectangles, one independent vector per
//! pin. A common label chooses a rectangle. Connect the 2k terminal
//! sites by a star of diameter at most two per edge.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const Sum = @import("wide.zig").Sum;
pub const Rectangle = @import("certified.zig").Rectangle;

pub const Frame = struct {
    rails: usize,
    axes: usize,
    /// The largest allowed binary denominator exponent of any coefficient.
    denominator: i64,

    pub fn width(f: Frame) !usize {
        if (f.rails == 0 or f.axes == 0 or f.axes > f.rails or f.denominator < 0 or
            f.rails >= @bitSizeOf(usize) / 2) return error.InvalidFrame;
        return @as(usize, 1) << @intCast(2 * f.rails);
    }

    pub fn upper(f: Frame, count: usize) !usize {
        _ = try f.width();
        if (count < 2) return 0;
        return (4 * f.axes - 2) * @as(usize, math.log2_int_ceil(usize, count));
    }

    pub fn gap(f: Frame, bound: usize) !usize {
        _ = try f.width();
        if (bound >= 2 * f.rails) return error.NoStrictSaving;
        return 2 * f.rails - bound;
    }
};

pub const Price = struct {
    /// The largest number of rectangles on a single nonrail slice.
    peak: usize,
    upper: usize,
    /// Zero when the elementary star alone gives no strict saving.
    margin: usize,
};

fn slices(f: Frame, values: []const Sum) !usize {
    const width = try f.width();
    if (values.len == 0 or values.len % width != 0) return error.InvalidShape;
    for (values) |v| {
        try v.validate();
        if (!v.divisible(-f.denominator)) return error.HeightExceeded;
    }
    return values.len / width;
}

/// Check every coefficient and replay the exact sum even for overlapping
/// rectangles, repeated labels and arbitrary signs. A client may supply
/// its own factorization, independently of the greedy cover below.
pub fn price(a: A, f: Frame, values: []const Sum, rectangles: []const Rectangle) !Price {
    const n = try slices(f, values);
    const width = values.len / n;
    const counts = try a.alloc(usize, n);
    defer a.free(counts);
    @memset(counts, 0);
    var peak: usize = 0;
    const replay = try a.alloc(Sum, values.len);
    @memset(replay, .{});
    defer {
        for (replay) |*v| v.deinit(a);
        a.free(replay);
    }
    for (rectangles) |r| {
        if (r.slice >= n or r.mask >= width or r.value & ~r.mask != 0) return error.InvalidRectangle;
        try r.coefficient.validate();
        if (!r.coefficient.divisible(-f.denominator)) return error.HeightExceeded;
        if (r.coefficient.signum() == 0) continue;
        counts[r.slice] += 1;
        peak = @max(peak, counts[r.slice]);
        // Enumerate only the free coordinates of the rectangle.
        const free = width - 1 - r.mask;
        var extra = free;
        while (true) {
            try replay[r.slice * width + (r.value | extra)].append(a, r.coefficient, false);
            if (extra == 0) break;
            extra = (extra - 1) & free;
        }
    }
    for (replay, values) |x, y| if (!try x.eql(a, y)) return error.InvalidDecomposition;
    const bound = try f.upper(peak);
    return .{ .peak = peak, .upper = bound, .margin = 2 * f.rails -| bound };
}

pub const Cover = struct {
    allocator: A,
    rectangles: []Rectangle,
    cost: Price,

    pub fn deinit(c: *Cover) void {
        for (c.rectangles) |*r| r.coefficient.deinit(c.allocator);
        c.allocator.free(c.rectangles);
        c.* = undefined;
    }

    pub fn verify(c: Cover, a: A, f: Frame, values: []const Sum) !void {
        if (!std.meta.eql(c.cost, try price(a, f, values, c.rectangles))) return error.InvalidPrice;
    }
};

/// Merge adjacent equal coefficients while their masks differ at one
/// position. The certificate owns its sparse digits and needs no access
/// to the source program once constructed.
pub fn cover(a: A, f: Frame, values: []const Sum) !Cover {
    const n = try slices(f, values);
    const width = values.len / n;
    var rs: std.ArrayList(Rectangle) = .empty;
    errdefer {
        for (rs.items) |*r| r.coefficient.deinit(a);
        rs.deinit(a);
    }
    for (values, 0..) |x, index| {
        if (x.signum() == 0) continue;
        var r = Rectangle{ .slice = index / width, .mask = width - 1, .value = index % width, .coefficient = try x.clone(a) };
        errdefer r.coefficient.deinit(a);
        while (rs.getLastOrNull()) |v| {
            const bit = v.value ^ r.value;
            if (v.slice != r.slice or v.mask != r.mask or bit == 0 or !math.isPowerOfTwo(bit) or
                !try v.coefficient.eql(a, r.coefficient)) break;
            var old = rs.pop().?;
            old.coefficient.deinit(a);
            r.value &= ~bit;
            r.mask &= ~bit;
        }
        try rs.append(a, r);
    }
    const cost = try price(a, f, values, rs.items);
    return .{ .allocator = a, .rectangles = try rs.toOwnedSlice(a), .cost = cost };
}

test "slices do not share a rank budget, overlapping certificates are summed" {
    const t = std.testing;
    const a = t.allocator;
    var one = try Sum.fromAtom(a, .{ .m = 1, .exp = -5000000000 });
    defer one.deinit(a);
    var minus = try one.shifted(a, 0, true);
    defer minus.deinit(a);
    const f = Frame{ .axes = 1, .rails = 1, .denominator = 5000000000 };
    const entries = [_]Sum{ one, one, one, one, minus, .{}, minus, .{} };
    var z = try cover(a, f, &entries);
    defer z.deinit();
    try t.expectEqual(2, z.rectangles.len);
    try t.expectEqual(1, z.cost.peak);
    try t.expectEqual(2, z.cost.margin);
    try z.verify(a, f, &entries);
    z.rectangles[0].mask = 3;
    try t.expectError(error.InvalidDecomposition, z.verify(a, f, &entries));
    const q = try price(a, f, entries[0..4], &.{
        .{ .slice = 0, .mask = 0, .value = 0, .coefficient = one },
        .{ .slice = 0, .mask = 1, .value = 1, .coefficient = one },
        .{ .slice = 0, .mask = 1, .value = 1, .coefficient = minus },
    });
    try t.expectEqual(3, q.peak);
    try t.expectError(error.NoStrictSaving, f.gap(q.upper));
}
