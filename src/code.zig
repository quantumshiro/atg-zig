//! Appendix A. Explicit finite abelian codes and affine cosets. Each site
//! alphabet is a product of cyclic groups, packed in mixed-radix order.
const std = @import("std");
const layout = @import("layout.zig");
const geo = @import("geometry.zig");
const gaussian = @import("gaussian.zig");
const Tensor = @import("tensor.zig").Tensor;
const alg = @import("algebra.zig");
const math = std.math;
const Allocator = std.mem.Allocator;

pub const Alphabet = struct {
    order: usize,
    /// Empty means one cyclic group of the specified order. The slice is borrowed.
    factors: []const usize = &.{},

    pub fn cyclic(n: usize) Alphabet {
        return .{ .order = n };
    }
    pub fn product(factors: []const usize) !Alphabet {
        return .{ .order = try layout.size(factors), .factors = factors };
    }
    fn validate(group: Alphabet) !void {
        if (group.order == 0 or (group.factors.len != 0 and try layout.size(group.factors) != group.order)) return error.InvalidGroup;
    }
    fn op(group: Alphabet, x: usize, y: usize, minus: bool) usize {
        if (group.factors.len == 0) return modOp(group.order, x, y, minus);
        var value: usize = 0;
        var left = x;
        var right = y;
        var stride: usize = 1;
        var i = group.factors.len;
        while (i != 0) {
            i -= 1;
            const n = group.factors[i];
            value += stride * modOp(n, left % n, right % n, minus);
            stride *= n;
            left /= n;
            right /= n;
        }
        return value;
    }
    fn modOp(n: usize, x: usize, y: usize, minus: bool) usize {
        if (minus) return if (x >= y) x - y else n - (y - x);
        return if (x >= n - y) x - (n - y) else x + y;
    }
};

fn checkWords(groups: []const Alphabet, entries: []const usize) !void {
    if (groups.len == 0 or entries.len % groups.len != 0) return error.InvalidShape;
    for (groups) |g| try g.validate();
    for (entries, 0..) |x, k| if (x >= groups[k % groups.len].order) return error.InvalidIndex;
}

pub const Code = struct {
    allocator: Allocator,
    groups: []const Alphabet,
    entries: []const usize,

    pub fn deinit(self: *Code) void {
        self.allocator.free(self.groups);
        self.allocator.free(self.entries);
        self.* = undefined;
    }
    pub fn count(c: Code) usize {
        return c.entries.len / c.groups.len;
    }
    pub fn word(c: Code, i: usize) []const usize {
        return c.entries[i * c.groups.len ..][0..c.groups.len];
    }

    /// Check uniqueness and the coset condition x - y + origin ∈ C.
    pub fn init(a: Allocator, groups: []const Alphabet, entries: []const usize) !Code {
        try checkWords(groups, entries);
        if (entries.len == 0) return error.EmptySet;
        const n = groups.len;
        const m = entries.len / n;
        var seen = std.StringHashMap(void).init(a);
        defer seen.deinit();
        for (0..m) |i| {
            const x = entries[i * n ..][0..n];
            if ((try seen.getOrPut(std.mem.sliceAsBytes(x))).found_existing) return error.DuplicateWord;
        }
        const w = try a.alloc(usize, n);
        defer a.free(w);
        for (0..m) |i| for (0..m) |j| {
            for (groups, 0..) |g, k| w[k] = g.op(g.op(entries[i * n + k], entries[j * n + k], true), entries[k], false);
            if (!seen.contains(std.mem.sliceAsBytes(w))) return error.NotCoset;
        };
        const owned = try a.dupe(Alphabet, groups);
        errdefer a.free(owned);
        return .{ .allocator = a, .groups = owned, .entries = try a.dupe(usize, entries) };
    }

    /// Enumerate a generated coset using a breadth-first traversal. The cap
    /// is checked before adding a word, independent of the ambient dimension.
    pub fn generate(a: Allocator, groups: []const Alphabet, generators: []const usize, offset: []const usize, cap: usize) !Code {
        try checkWords(groups, generators);
        try checkWords(groups, offset);
        if (offset.len != groups.len) return error.InvalidShape;
        if (cap == 0) return error.TooManyWords;
        var scratch = std.heap.ArenaAllocator.init(a);
        defer scratch.deinit();
        const temp = scratch.allocator();
        var seen = std.StringHashMap(void).init(temp);
        var list: std.ArrayList(usize) = .empty;
        errdefer list.deinit(a);
        try list.appendSlice(a, offset);
        try seen.put(std.mem.sliceAsBytes(offset), {});
        const n = groups.len;
        const w = try temp.alloc(usize, n);
        var i: usize = 0;
        while (i < list.items.len) : (i += n) {
            for (0..generators.len / n) |j| {
                for (groups, 0..) |g, k| w[k] = g.op(list.items[i + k], generators[j * n + k], false);
                const key = std.mem.sliceAsBytes(w);
                if (seen.contains(key)) continue;
                if (list.items.len / n == cap) return error.TooManyWords;
                try seen.put(try temp.dupe(u8, key), {});
                try list.appendSlice(a, w);
            }
        }
        const owned = try a.dupe(Alphabet, groups);
        errdefer a.free(owned);
        return .{ .allocator = a, .groups = owned, .entries = try list.toOwnedSlice(a) };
    }

    pub fn dense(c: Code, comptime K: type, a: Allocator) !Tensor(K) {
        const dims = try a.alloc(usize, c.groups.len);
        defer a.free(dims);
        for (dims, c.groups) |*d, g| d.* = g.order;
        var out = try Tensor(K).init(a, dims);
        errdefer out.deinit();
        for (0..c.count()) |i| try out.set(c.word(i), alg.Ops(K).one);
        return out;
    }

    pub fn projectionSize(c: Code, a: Allocator, indices: []const usize) !usize {
        try layout.checkSet(c.groups.len, indices);
        if (indices.len == 0) return 1;
        const keys = try a.alloc(usize, try math.mul(usize, c.count(), indices.len));
        defer a.free(keys);
        var set = std.StringHashMap(void).init(a);
        defer set.deinit();
        for (0..c.count()) |i| {
            const dest = keys[i * indices.len ..][0..indices.len];
            const x = c.word(i);
            for (dest, indices) |*v, j| v.* = x[j];
            try set.put(std.mem.sliceAsBytes(dest), {});
        }
        return set.count();
    }
    /// Equation (A.7). Remains valid in positive characteristic.
    pub fn cutRank(c: Code, a: Allocator, left: []const usize) !usize {
        const u = try c.projectionSize(a, left);
        const right = try a.alloc(usize, c.groups.len - left.len);
        defer a.free(right);
        var k: usize = 0;
        for (0..c.groups.len) |j| {
            if (layout.contains(left, j)) continue;
            right[k] = j;
            k += 1;
        }
        const v = try c.projectionSize(a, right);
        return @intCast(@divExact(@as(u128, u) * v, c.count()));
    }
    pub fn logRank(c: Code, a: Allocator, left: []const usize) !f64 {
        return @log2(@as(f64, @floatFromInt(try c.cutRank(a, left))));
    }
    pub fn logProjection(c: Code, a: Allocator, left: []const usize) !f64 {
        return @log2(@as(f64, @floatFromInt(try c.projectionSize(a, left))));
    }
    pub fn value(c: Code, a: Allocator, xs: []const geo.Point, comptime rule: gaussian.Rule) !f64 {
        if (xs.len != c.groups.len) return error.InvalidShape;
        return gaussian.planar(a, xs, c, rule);
    }
    pub fn spatialValue(c: Code, a: Allocator, xs: []const [3]f64, comptime rule: gaussian.Rule) !f64 {
        if (xs.len != c.groups.len) return error.InvalidShape;
        return gaussian.spatial(a, xs, c, rule, 128 * std.math.floatEps(f64));
    }
    pub fn extrudedValue(c: Code, a: Allocator, xs: []const geo.Point, segments: []const geo.Point) !f64 {
        try geo.Plane.validate(segments);
        var width: f64 = 0;
        for (segments) |v| width += geo.Plane.norm(v);
        return alg.Ops(f64).check(try c.value(a, xs, .cut) + width * @log2(@as(f64, @floatFromInt(c.count()))));
    }
    /// Lemma A.4. Label each symbol by its rank within its coset of πⱼ ker π_prefix.
    /// The encoding table has one row for each codeword and columns in reading order.
    pub fn digits(c: Code, a: Allocator, order: []const usize) !Digits {
        const n = c.groups.len;
        try layout.permutation(n, order);
        const radices = try a.alloc(usize, n);
        errdefer a.free(radices);
        const encoded = try a.alloc(usize, c.entries.len);
        errdefer a.free(encoded);
        const decoder = try a.alloc(usize, c.count());
        errdefer a.free(decoder);
        const kernel = try a.alloc(usize, c.count());
        defer a.free(kernel);
        const base = c.word(0);
        for (order, 0..) |j, k| {
            const g = c.groups[j];
            var size: usize = 0;
            outer: for (0..c.count()) |i| {
                const w = c.word(i);
                for (order[0..k]) |s| if (w[s] != base[s]) continue :outer;
                const diff = g.op(w[j], base[j], true);
                if (layout.contains(kernel[0..size], diff)) continue;
                kernel[size] = diff;
                size += 1;
            }
            radices[k] = size;
            for (0..c.count()) |i| {
                const symbol = c.word(i)[j];
                var rank: usize = 0;
                for (kernel[0..size]) |h| rank += @intFromBool(g.op(symbol, h, false) < symbol);
                encoded[i * n + k] = rank;
            }
        }
        if (try layout.size(radices) != c.count()) return error.NotBijective;
        @memset(decoder, c.count());
        for (0..c.count()) |i| {
            const k = try layout.encode(radices, encoded[i * n ..][0..n]);
            if (decoder[k] != c.count()) return error.NotBijective;
            decoder[k] = i;
        }
        return .{ .allocator = a, .radices = radices, .encoded = encoded, .decoder = decoder };
    }
};

pub const Digits = struct {
    allocator: Allocator,
    radices: []const usize,
    encoded: []const usize,
    decoder: []const usize,
    pub fn deinit(d: *Digits) void {
        d.allocator.free(d.radices);
        d.allocator.free(d.encoded);
        d.allocator.free(d.decoder);
        d.* = undefined;
    }
    pub fn row(d: Digits, i: usize) []const usize {
        return d.encoded[i * d.radices.len ..][0..d.radices.len];
    }
    pub fn wordIndex(d: Digits, symbols: []const usize) !usize {
        return d.decoder[try layout.encode(d.radices, symbols)];
    }
};

test "A.4 parity first and second; both orders decode" {
    const a = std.testing.allocator;
    var c = try Code.generate(a, &.{ .cyclic(2), .cyclic(4) }, &.{ 1, 1 }, &.{ 0, 0 }, 4);
    defer c.deinit();
    var p = try c.digits(a, &.{ 0, 1 });
    defer p.deinit();
    var q = try c.digits(a, &.{ 1, 0 });
    defer q.deinit();
    try std.testing.expectEqualSlices(usize, &.{ 2, 2 }, p.radices);
    try std.testing.expectEqualSlices(usize, &.{ 4, 1 }, q.radices);
    for (0..4) |i| {
        try std.testing.expectEqualSlices(usize, &.{ i % 2, i / 2 }, p.row(i));
        try std.testing.expectEqual(i, try p.wordIndex(p.row(i)));
        try std.testing.expectEqual(i, try q.wordIndex(q.row(i)));
    }
    try std.testing.expectError(error.TooManyWords, Code.generate(a, c.groups, &.{ 1, 1 }, &.{ 0, 0 }, 2));
}

test "A.1, A.5, and independent flattenings of an affine (x,y,x,x+y) code" {
    const a = std.testing.allocator;
    var c = try Code.generate(a, &([_]Alphabet{.cyclic(2)} ** 4), &.{ 1, 0, 1, 1, 0, 1, 0, 1 }, &.{ 0, 1, 1, 0 }, 8);
    defer c.deinit();
    var checked = try Code.init(a, c.groups, c.entries);
    defer checked.deinit();
    const F = alg.PrimeField(2);
    var y = try checked.dense(F, a);
    defer y.deinit();
    const xs = &[_]geo.Point{ .{ 0, 0 }, .{ 2, 0 }, .{ 1, 3 }, .{ 0, 1 } };
    const cut = try c.value(a, xs, .cut);
    const greedy = try c.value(a, xs, .greedy);
    const ys = [_][3]f64{ .{ 0, 1, 2 }, .{ 3, 1, 0 }, .{ -1, 1, 3 }, .{ 1, 6, 1 } };
    const spatial = try c.spatialValue(a, &ys, .cut);
    try std.testing.expectApproxEqAbs(spatial, try c.spatialValue(a, &ys, .greedy), 1e-11);
    try std.testing.expectApproxEqAbs(spatial, try gaussian.spatial(a, &ys, gaussian.DenseCuts(F){ .tensor = y }, .cut, 1e-12), 1e-11);
    const dense = try gaussian.planar(a, xs, gaussian.DenseCuts(F){ .tensor = y }, .cut);
    try std.testing.expectApproxEqAbs(cut, greedy, 1e-12);
    try std.testing.expectApproxEqAbs(cut, dense, 1e-12);
    try std.testing.expectApproxEqAbs(cut + 10, try c.extrudedValue(a, xs, &.{.{ 3, 4 }}), 1e-12);
    for (0..16) |cut_id| {
        var buf: [4]usize = undefined;
        var n: usize = 0;
        for (0..4) |j| {
            if (cut_id & (@as(usize, 1) << @intCast(j)) != 0) {
                buf[n] = j;
                n += 1;
            }
        }
        try std.testing.expectEqual(try c.cutRank(a, buf[0..n]), try y.cutRank(a, buf[0..n]));
    }
}

test "noncyclic local alphabet and invalid subgroup" {
    const a = std.testing.allocator;
    const g = try Alphabet.product(&.{ 2, 2 });
    var c = try Code.init(a, &.{ g, .cyclic(2) }, &.{ 0, 0, 1, 1, 2, 1, 3, 0 });
    defer c.deinit();
    try std.testing.expectEqual(2, try c.cutRank(a, &.{1}));
    try std.testing.expectError(error.NotCoset, Code.init(a, &.{ .cyclic(4), .cyclic(2) }, c.entries));
    try std.testing.expectError(error.DuplicateWord, Code.init(a, &.{g}, &.{ 0, 0 }));
}
