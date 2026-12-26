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

/// Nonzero blocks of a flattening. For codewords i and j the row
/// from i and column from j are compatible iff state[i] == state[j].
/// Each representative selects a row and a column of an identity minor.
pub const CutBlocks = struct {
    allocator: Allocator,
    left_size: usize,
    right_size: usize,
    state: []const usize,
    representatives: []const usize,

    pub fn deinit(b: *CutBlocks) void {
        b.allocator.free(b.state);
        b.allocator.free(b.representatives);
        b.* = undefined;
    }

    pub fn rank(b: CutBlocks) usize {
        return b.representatives.len;
    }

    pub fn rowsPerBlock(b: CutBlocks) usize {
        return @divExact(b.left_size, b.rank());
    }

    pub fn colsPerBlock(b: CutBlocks) usize {
        return @divExact(b.right_size, b.rank());
    }

    /// Check every pair of words by gluing their two projections and
    /// consulting the original code. Costs O(|C|² times the number of sites).
    pub fn verify(b: CutBlocks, a: Allocator, c: Code, left: []const usize) !void {
        if (b.state.len != c.count() or b.rank() == 0 or b.rank() > c.count()) return error.InvalidBlock;
        const pick = try layout.mask(a, c.groups.len, left);
        defer a.free(pick);
        const right = try a.alloc(usize, pick.len - left.len);
        defer a.free(right);
        var j: usize = 0;
        for (pick, 0..) |in_left, k| if (!in_left) {
            right[j] = k;
            j += 1;
        };
        if (b.left_size != try c.projectionSize(a, left) or b.right_size != try c.projectionSize(a, right))
            return error.InvalidBlock;
        if (b.left_size % b.rank() != 0 or b.right_size % b.rank() != 0 or
            @as(u128, b.rank()) * c.count() != @as(u128, b.left_size) * b.right_size)
            return error.InvalidBlock;
        for (b.representatives, 0..) |r, k| if (r >= c.count() or b.state[r] != k) return error.InvalidBlock;
        var words = std.StringHashMap(void).init(a);
        defer words.deinit();
        for (0..c.count()) |i| try words.put(std.mem.sliceAsBytes(c.word(i)), {});
        const pair = try a.alloc(usize, c.groups.len);
        defer a.free(pair);
        for (b.state, 0..) |s, i| {
            if (s >= b.rank()) return error.InvalidBlock;
            for (b.state, 0..) |t, k| {
                for (pair, pick, c.word(i), c.word(k)) |*v, in_left, u, w| v.* = if (in_left) u else w;
                if (words.contains(std.mem.sliceAsBytes(pair)) != (s == t)) return error.InvalidBlock;
            }
        }
    }

    fn root(parent: []usize, start: usize) usize {
        var node = start;
        while (parent[node] != node) {
            parent[node] = parent[parent[node]];
            node = parent[node];
        }
        return node;
    }

    fn connect(parent: []usize, sizes: []usize, index: *std.StringHashMap(usize), key: []const usize, word: usize) !void {
        const entry = try index.getOrPut(std.mem.sliceAsBytes(key));
        if (!entry.found_existing) {
            entry.value_ptr.* = word;
            return;
        }
        var x = root(parent, entry.value_ptr.*);
        var y = root(parent, word);
        if (x == y) return;
        if (sizes[y] > sizes[x]) std.mem.swap(usize, &x, &y);
        parent[y] = x;
        sizes[x] += sizes[y];
    }
};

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
    /// Form the quotient by the sum of the left and right kernels.
    /// Union words with one equal projection, using separate hash tables
    /// for the two sides even when their tuple dimensions coincide.
    pub fn cutBlocks(c: Code, a: Allocator, left: []const usize) !CutBlocks {
        const pick = try layout.mask(a, c.groups.len, left);
        defer a.free(pick);
        const keys = try a.alloc(usize, c.entries.len);
        defer a.free(keys);
        const parent = try a.alloc(usize, c.count());
        defer a.free(parent);
        const sizes = try a.alloc(usize, c.count());
        defer a.free(sizes);
        @memset(sizes, 1);
        var l = std.StringHashMap(usize).init(a);
        defer l.deinit();
        var r = std.StringHashMap(usize).init(a);
        defer r.deinit();
        for (0..c.count()) |i| {
            const key = keys[i * pick.len ..][0..pick.len];
            var j: usize = 0;
            var k = left.len;
            for (pick, c.word(i)) |in_left, symbol| {
                if (in_left) {
                    key[j] = symbol;
                    j += 1;
                } else {
                    key[k] = symbol;
                    k += 1;
                }
            }
            parent[i] = i;
            try CutBlocks.connect(parent, sizes, &l, key[0..left.len], i);
            try CutBlocks.connect(parent, sizes, &r, key[left.len..], i);
        }
        const states = try a.alloc(usize, c.count());
        errdefer a.free(states);
        var representatives: std.ArrayList(usize) = .empty;
        defer representatives.deinit(a);
        // Reuse the sizes array to label components by first occurrence.
        @memset(sizes, c.count());
        for (states, 0..) |*state, i| {
            const root = CutBlocks.root(parent, i);
            if (sizes[root] == c.count()) {
                sizes[root] = representatives.items.len;
                try representatives.append(a, i);
            }
            state.* = sizes[root];
        }
        if (@as(u128, l.count()) * r.count() != @as(u128, representatives.items.len) * c.count())
            return error.NotCoset;
        return .{ .allocator = a, .left_size = l.count(), .right_size = r.count(), .state = states, .representatives = try representatives.toOwnedSlice(a) };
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
    /// Theorem A.1 in any finite dimension, including dimension zero.
    /// In exact arithmetic the two endpoints bracket the expectation.
    /// Floating-point evaluation adds roundoff to both bounds.
    pub fn bounds(c: Code, comptime d: usize, a: Allocator, xs: []const [d]f64, options: gaussian.grid.Options) !gaussian.grid.Bounds {
        if (xs.len != c.groups.len) return error.InvalidShape;
        return gaussian.codeBounds(d, a, xs, c, options);
    }

    /// Duplicate every local alphabet and word in copy-major order.
    /// The number of codewords stays fixed. The alphabet factors still
    /// borrow the original cyclic decompositions.
    pub fn repeated(c: Code, a: Allocator, copies: usize) !Code {
        if (copies == 0) return error.EmptySet;
        const new_count = try math.mul(usize, c.groups.len, copies);
        const length = try math.mul(usize, c.entries.len, copies);
        const groups = try a.alloc(Alphabet, new_count);
        errdefer a.free(groups);
        const entries = try a.alloc(usize, length);
        for (0..copies) |t| {
            const off = t * c.groups.len;
            @memcpy(groups[off..][0..c.groups.len], c.groups);
            for (0..c.count()) |i| @memcpy(entries[i * new_count + off ..][0..c.groups.len], c.word(i));
        }
        return .{ .allocator = a, .groups = groups, .entries = entries };
    }

    /// A.2–A.3. Evaluate the interval after adding the zonotope
    /// generated by the segments. No enumeration of 2^k sums is needed.
    pub fn extrudedBounds(c: Code, comptime d: usize, a: Allocator, xs: []const [d]f64, segments: []const [d]f64, options: gaussian.grid.Options) !gaussian.grid.Bounds {
        const E = geo.Euclidean(d);
        try E.validate(segments);
        var interval = try c.bounds(d, a, xs, options);
        var length: f64 = 0;
        for (segments) |v| length = try alg.Ops(f64).check(length + E.norm(v));
        const increment = length * @log2(@as(f64, @floatFromInt(c.count())));
        interval.lower = try alg.Ops(f64).check(interval.lower + increment);
        interval.upper = try alg.Ops(f64).check(interval.upper + increment);
        return interval;
    }

    pub fn extrudedValue(c: Code, a: Allocator, xs: []const geo.Point, segments: []const geo.Point) !f64 {
        try geo.Plane.validate(segments);
        var width: f64 = 0;
        for (segments) |v| width += geo.Plane.norm(v);
        return alg.Ops(f64).check(try c.value(a, xs, .cut) + width * @log2(@as(f64, @floatFromInt(c.count()))));
    }
    /// Evaluate a digit from just one alphabet symbol, given the
    /// projection order. The remaining codeword is never needed.
    pub fn symbolDigit(c: Code, a: Allocator, order: []const usize, k: usize, symbol: usize) !usize {
        try layout.permutation(c.groups.len, order);
        if (k >= order.len) return error.InvalidIndex;
        const j = order[k];
        const g = c.groups[j];
        if (symbol >= g.order) return error.InvalidIndex;
        const base = c.word(0);
        var distinct = std.AutoHashMap(usize, void).init(a);
        defer distinct.deinit();
        var rank: usize = 0;
        outer: for (0..c.count()) |i| {
            const w = c.word(i);
            for (order[0..k]) |s| if (base[s] != w[s]) continue :outer;
            const diff = g.op(w[j], base[j], true);
            if ((try distinct.getOrPut(diff)).found_existing) continue;
            rank += @intFromBool(g.op(symbol, diff, false) < symbol);
        }
        return rank;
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
    /// Decode the coordinate at the end of a feasible prefix. Use the
    /// first complete digit word with this prefix. Later digits cannot
    /// affect the requested symbol.
    pub fn prefixSymbol(d: Digits, c: Code, order: []const usize, prefix: []const usize) !usize {
        try layout.permutation(c.groups.len, order);
        if (d.radices.len != order.len or prefix.len == 0 or prefix.len > order.len) return error.InvalidShape;
        const head = try layout.encode(d.radices[0..prefix.len], prefix);
        const rest = try layout.size(d.radices[prefix.len..]);
        const key = try math.mul(usize, head, rest);
        if (key >= d.decoder.len or d.decoder[key] >= c.count()) return error.InvalidIndex;
        return c.word(d.decoder[key])[order[prefix.len - 1]];
    }

    /// Check all local encodings, all prefix decodings, the exact
    /// projection ratios and the inverse table independently.
    pub fn verify(d: Digits, a: Allocator, c: Code, order: []const usize) !void {
        try layout.permutation(c.groups.len, order);
        if (d.radices.len != order.len or d.decoder.len != c.count() or d.encoded.len != c.entries.len)
            return error.InvalidShape;
        var prev: usize = 1;
        for (order, d.radices, 0..) |j, m, k| {
            const next = try c.projectionSize(a, order[0 .. k + 1]);
            if (m == 0 or try math.mul(usize, prev, m) != next) return error.InvalidRadix;
            prev = next;
            for (0..c.count()) |i| {
                const label = try c.symbolDigit(a, order, k, c.word(i)[j]);
                if (label != d.row(i)[k]) return error.InvalidDigit;
                const symbol = try d.prefixSymbol(c, order, d.row(i)[0 .. k + 1]);
                if (symbol != c.word(i)[j]) return error.InvalidDecoder;
            }
        }
        for (0..c.count()) |i| if (try d.wordIndex(d.row(i)) != i) return error.InvalidDecoder;
    }

    pub fn wordIndex(d: Digits, symbols: []const usize) !usize {
        const k = try layout.encode(d.radices, symbols);
        if (k >= d.decoder.len or d.decoder[k] >= d.decoder.len) return error.InvalidDecoder;
        return d.decoder[k];
    }
};

test "A.1 quotient states, rectangular all-ones blocks and an identity minor" {
    const t = std.testing;
    const a = t.allocator;
    const groups = [_]Alphabet{ .cyclic(2), .cyclic(2), .cyclic(2), .cyclic(3) };
    // The two sides share one bit and have independent local alphabets of sizes 2 and 3.
    var c = try Code.generate(a, &groups, &.{ 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1 }, &.{ 0, 0, 1, 2 }, 12);
    defer c.deinit();
    var blocks = try c.cutBlocks(a, &.{ 1, 0 });
    defer blocks.deinit();
    try blocks.verify(a, c, &.{ 0, 1 });
    try t.expectEqual(2, blocks.rank());
    try t.expectEqual(2, blocks.rowsPerBlock());
    try t.expectEqual(3, blocks.colsPerBlock());
    const bad = try a.dupe(usize, blocks.state);
    defer a.free(bad);
    var corrupt = blocks;
    corrupt.state = bad;
    bad[bad.len - 1] ^= 1;
    try t.expectError(error.InvalidBlock, corrupt.verify(a, c, &.{ 0, 1 }));
    try t.expectError(error.DuplicateIndex, c.cutBlocks(a, &.{ 1, 1 }));
    for (0..16) |mask| {
        var side: [4]usize = undefined;
        var n: usize = 0;
        for (0..4) |j| if ((mask >> @intCast(j)) & 1 != 0) {
            side[n] = j;
            n += 1;
        };
        var b = try c.cutBlocks(a, side[0..n]);
        defer b.deinit();
        try b.verify(a, c, side[0..n]);
        try t.expectEqual(try c.cutRank(a, side[0..n]), b.rank());
    }
}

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

test "A.4 known alphabets, independent local readout and all prefixes in an affine code" {
    const t = std.testing;
    const a = t.allocator;
    const g = [_]Alphabet{ .cyclic(2), .cyclic(4), .cyclic(2), .cyclic(4) };
    var c = try Code.generate(a, &g, &.{ 1, 1, 0, 1, 0, 0, 1, 2 }, &.{ 1, 1, 1, 3 }, 8);
    defer c.deinit();
    const order = [_]usize{ 0, 3, 2, 1 };
    var d = try c.digits(a, &order);
    defer d.deinit();
    try d.verify(a, c, &order);
    try t.expectError(error.InvalidIndex, c.symbolDigit(a, &order, 0, 2));
    try t.expectError(error.InvalidShape, d.prefixSymbol(c, &order, &.{}));
    const encoded = try a.dupe(usize, d.encoded);
    defer a.free(encoded);
    var copy = d;
    copy.encoded = encoded;
    encoded[0] ^= 1;
    try t.expectError(error.InvalidDigit, copy.verify(a, c, &order));
    const decoder = try a.dupe(usize, d.decoder);
    defer a.free(decoder);
    copy = d;
    copy.decoder = decoder;
    std.mem.swap(usize, &decoder[0], &decoder[1]);
    try t.expectError(error.InvalidDecoder, copy.verify(a, c, &order));
}

test "A.1–A.3 directional grid, explicit endpoint sums and zero-dimensional placement" {
    const t = std.testing;
    const a = t.allocator;
    const groups = [_]Alphabet{ .cyclic(2), .cyclic(4) };
    var c = try Code.generate(a, &groups, &.{ 1, 1 }, &.{ 0, 0 }, 4);
    defer c.deinit();
    const zero = try c.bounds(0, a, &.{ .{}, .{} }, .{});
    try t.expectEqual(0, zero.lower);
    try t.expectEqual(0, zero.upper);
    const p = [_][4]f64{ .{ 3, 8, -2, 1 }, .{ 6, 12, -2, 1 } };
    const b = try c.bounds(4, a, &p, .{ .half_intervals = 3 });
    try t.expect(b.lower < 5 and 5 < b.upper);
    try t.expectEqual(2, b.active_dimensions);
    try t.expectEqual(4 + 64 + 49, b.evaluations);
    try t.expectError(error.OperationBudgetExceeded, c.bounds(4, a, &p, .{ .half_intervals = 3, .max_evaluations = b.evaluations - 1 }));
    try t.expectError(error.EmptySet, c.repeated(a, 0));
    const add = try c.extrudedBounds(4, a, &p, &.{ .{ 0, 0, 3, 4 }, .{ 0, 1, 0, 0 } }, .{ .half_intervals = 3 });
    try t.expectApproxEqAbs(b.lower + 12, add.lower, 1e-12);
    try t.expectApproxEqAbs(b.upper + 12, add.upper, 1e-12);
    const sites = [_]geo.Point{ .{ 0, 0 }, .{ 3, 4 } };
    const v = [_]geo.Point{ .{ 0, 1 }, .{ 2, -1 }, .{ 0, 0 } };
    var repeated = try c.repeated(a, 8);
    defer repeated.deinit();
    var positions: [16]geo.Point = undefined;
    for (0..8) |k| {
        var delta: geo.Point = @splat(0);
        for (v, 0..) |z, i| if ((k >> @intCast(i)) & 1 != 0) {
            delta = geo.Plane.add(delta, z);
        };
        for (sites, 0..) |x, i| positions[2 * k + i] = geo.Plane.add(x, delta);
    }
    const expected = try c.extrudedValue(a, &sites, &v);
    try t.expectApproxEqAbs(expected, try repeated.value(a, &positions, .cut), 1e-10);
    try t.expectApproxEqAbs(expected, try repeated.value(a, &positions, .greedy), 1e-10);
}
