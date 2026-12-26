//! Readable labels (§4). A local basis vector carries a symbol from 0..q.
//! Different sites can use different lookup tables.
const std = @import("std");
const alg = @import("algebra.zig");
const layout = @import("layout.zig");
const Tensor = @import("tensor.zig").Tensor;
const Allocator = std.mem.Allocator;

pub const Reader = struct {
    site: usize,
    symbols: []const usize,
};
pub const Label = struct {
    readers: []const Reader,
    q: usize,

    pub fn validate(label: Label, dims: []const usize) !void {
        if (label.readers.len == 0 or label.q == 0) return error.EmptySet;
        for (label.readers, 0..) |r, i| {
            if (r.site >= dims.len or dims[r.site] != r.symbols.len) return error.InvalidShape;
            for (label.readers[0..i]) |prev| if (prev.site == r.site) return error.DuplicateIndex;
            for (r.symbols) |s| if (s >= label.q) return error.InvalidIndex;
        }
    }
    fn read(label: Label, coords: []const usize) !usize {
        const first = label.readers[0];
        const v = first.symbols[coords[first.site]];
        for (label.readers[1..]) |r| if (r.symbols[coords[r.site]] != v) return error.NotReadable;
        return v;
    }

    /// Validate every nonzero entry and return its symbol. Null entries mark
    /// zeros. A zero tensor has no readable support in Corollary 4.1.
    pub fn readings(label: Label, comptime K: type, a: Allocator, t: Tensor(K)) ![]?usize {
        try label.validate(t.dims);
        const out = try a.alloc(?usize, t.data.len);
        errdefer a.free(out);
        const coords = try a.alloc(usize, t.dims.len);
        defer a.free(coords);
        var any = false;
        for (t.data, out, 0..) |x, *v, i| {
            if (alg.Ops(K).eql(x, alg.Ops(K).zero)) {
                v.* = null;
                continue;
            }
            try layout.decode(t.dims, i, coords);
            v.* = try label.read(coords);
            any = true;
        }
        if (!any) return error.ZeroTensor;
        return out;
    }

    pub fn block(label: Label, comptime K: type, a: Allocator, t: Tensor(K), j: usize) !Tensor(K) {
        if (j >= label.q) return error.InvalidIndex;
        const rs = try label.readings(K, a, t);
        defer a.free(rs);
        const out = try Tensor(K).init(a, t.dims);
        for (rs, t.data, out.data) |s, x, *y| {
            if (s == j) y.* = x;
        }
        return out;
    }

    /// Append one register at each listed site. Supply padded unit legs in t
    /// to copy to entirely new sites. The appended digit is least significant.
    pub fn extend(label: Label, comptime K: type, a: Allocator, t: Tensor(K), sites: []const usize) !Tensor(K) {
        try layout.checkSet(t.dims.len, sites);
        const rs = try label.readings(K, a, t);
        defer a.free(rs);
        const dims = try a.dupe(usize, t.dims);
        defer a.free(dims);
        for (sites) |i| dims[i] = try std.math.mul(usize, dims[i], label.q);
        const coords = try a.alloc(usize, dims.len);
        defer a.free(coords);
        var out = try Tensor(K).init(a, dims);
        errdefer out.deinit();
        for (rs, t.data, 0..) |r, x, k| {
            const s = r orelse continue;
            try layout.decode(t.dims, k, coords);
            for (sites) |i| coords[i] = coords[i] * label.q + s;
            try out.set(coords, x);
        }
        return out;
    }
};

test "read a binary symbol, copy to a third site and recover blocks" {
    const a = std.testing.allocator;
    const Target = @import("shared.zig").Target;
    const input = Target{ .sites = 3, .labels = &.{.{ .sites = &.{ 0, 1 }, .dim = 2 }} };
    const output = Target{ .sites = 3, .labels = &.{.{ .sites = &.{ 0, 1, 2 }, .dim = 2 }} };
    var x = try input.dense(i64, a);
    defer x.deinit();
    const l = Label{ .q = 2, .readers = &.{ .{ .site = 0, .symbols = &.{ 0, 1 } }, .{ .site = 1, .symbols = &.{ 0, 1 } } } };
    var y = try l.extend(i64, a, x, &.{2});
    defer y.deinit();
    var z = try output.dense(i64, a);
    defer z.deinit();
    try std.testing.expect(y.eql(z));
    var b = try l.block(i64, a, y, 0);
    defer b.deinit();
    var c = try l.block(i64, a, y, 1);
    defer c.deinit();
    var sum = try b.add(a, c);
    defer sum.deinit();
    try std.testing.expect(sum.eql(y));
    x.data[1] = 1;
    try std.testing.expectError(error.NotReadable, l.extend(i64, a, x, &.{2}));
}

/// §7.1. The equality test is a linear combination of products of local
/// powers. For exact arithmetic choose Rational or a suitable prime field.
pub fn ZeroTest(comptime K: type) type {
    const F = @import("polynomial.zig").Family(K, 1);
    const R = alg.Ops(K);
    return struct {
        const Self = @This();
        allocator: Allocator,
        bound: i32,
        nodes: []F.Point,
        weights: []K,

        pub fn init(a: Allocator, bound: u31) !Self {
            const len = @as(usize, bound) * 2 + 1;
            const xs = try a.alloc(F.Point, len);
            errdefer a.free(xs);
            const es = try a.alloc(F.Exponent, len);
            defer a.free(es);
            const ys = try a.alloc(K, len);
            defer a.free(ys);
            for (0..len) |i| {
                xs[i] = .{try R.fromInt(i + 1)};
                es[i] = .{@intCast(@as(i64, @intCast(i)) - bound)};
                ys[i] = if (i == bound) R.one else R.zero;
            }
            const ws = try F.weights(a, xs, es, ys);
            return .{ .allocator = a, .bound = bound, .nodes = xs, .weights = ws };
        }
        pub fn deinit(self: *Self) void {
            self.allocator.free(self.nodes);
            self.allocator.free(self.weights);
            self.* = undefined;
        }
        pub fn evaluate(self: Self, terms: []const i32) !K {
            var total: i128 = 0;
            for (terms) |term| total += term;
            if (@abs(total) > self.bound) return error.OutOfRange;
            var sum = R.zero;
            for (self.nodes, self.weights) |node, w| {
                var x = w;
                for (terms) |term| x = try R.mul(x, try F.monomial(.{term}, node));
                sum = try R.add(sum, x);
            }
            return sum;
        }
    };
}

/// The first equation is checked per block. The other two are summed over
/// all blocks, even if the different readers on A disagree.
pub const CopyTest = struct {
    linear: bool = true,
    squares: i256 = 0,
    auxiliary: i256 = 0,

    pub fn accepts(self: CopyTest) bool {
        return self.linear and self.squares == 0 and self.auxiliary == 0;
    }
};

/// Inputs and returned diagonals have block-major order [block, reader].
/// One fresh output g[k] is placed at the destination per block.
pub fn consistentMap(q: usize, readers: usize, input: []const usize, g: []const usize, returned: []const usize) !CopyTest {
    if (q == 0 or readers == 0 or input.len != try std.math.mul(usize, readers, g.len) or input.len != returned.len) return error.InvalidShape;
    var result: CopyTest = .{};
    for (g, 0..) |y, k| {
        if (y >= q) return error.InvalidIndex;
        const xs = input[k * readers ..][0..readers];
        const vs = returned[k * readers ..][0..readers];
        const x: i256 = xs[0];
        const a: i256 = vs[0];
        const r: i256 = readers - 1;
        var delta: i256 = -r * a;
        result.squares += @as(i256, y) * y - x * x + 2 * r * x * a;
        result.auxiliary -= r * a * a;
        if (x >= q or a >= q) return error.InvalidIndex;
        for (xs[1..], vs[1..]) |u, v| {
            if (u >= q or v >= q) return error.InvalidIndex;
            delta += v;
            result.squares -= 2 * @as(i256, u) * v;
            result.auxiliary += @as(i256, v) * v;
        }
        if (y != x + delta) result.linear = false;
    }
    return result;
}

test "Vandermonde equality selector factors over local signed terms" {
    const Q = alg.Rational;
    var selector = try ZeroTest(Q).init(std.testing.allocator, 3);
    defer selector.deinit();
    for (0..7) |i| {
        const z = try selector.evaluate(&.{ -4, 2, @as(i32, @intCast(i)) - 1 });
        try std.testing.expect(z.eql(if (i == 3) Q.one else Q.zero));
    }
    try std.testing.expectError(error.OutOfRange, selector.evaluate(&.{ 2, 2 }));
}

test "copy two blocks on three readers, with an independent diagonal per block" {
    const t = std.testing;
    var word: [10]usize = undefined;
    const ds: [10]usize = @splat(2);
    for (0..1024) |i| {
        try layout.decode(&ds, i, &word);
        const x = word[0];
        const y = word[1];
        const result = try consistentMap(2, 3, &.{ x, x, x, y, y, y }, word[2..4], word[4..]);
        const copied = x == word[2] and y == word[3];
        const diag = word[4] == word[5] and word[5] == word[6] and word[7] == word[8] and word[8] == word[9];
        try t.expectEqual(copied and diag, result.accepts());
    }
    // On inconsistent inputs the local products use distinct readings.
    try t.expect((try consistentMap(2, 2, &.{ 0, 1 }, &.{0}, &.{ 0, 0 })).accepts());
    try t.expect(!(try consistentMap(2, 2, &.{ 0, 1 }, &.{0}, &.{ 1, 1 })).accepts());
}
