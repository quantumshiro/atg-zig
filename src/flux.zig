//! §7.2. The optimal incoming set can vary with the direction.
//! Its flux is the width of the polytope of all determining sets.
//! See AtgCheck.Flux.optimum and AtgCheck.Flux.boundary.
const std = @import("std");
const Allocator = std.mem.Allocator;
const math = std.math;
const Tensor = @import("tensor.zig").Tensor;
const geom = @import("geometry.zig");
const gaussian = @import("gaussian.zig");
const layout = @import("layout.zig");
const finite = @import("algebra.zig").Ops(f64).check;

pub const Limits = struct {
    /// Number of partial projections inspected, including the empty one.
    max_nodes: usize = 1_000_000,
    /// Total number of entries across all inverse tables.
    max_decoder_entries: usize = 8_000_000,
};

pub const Choice = struct {
    legs: []const usize,
    /// The support index of each projected word in mixed-radix order.
    inverse: []const usize,

    fn release(self: Choice, a: Allocator) void {
        a.free(self.legs);
        a.free(self.inverse);
    }
};

pub const Symbol = struct {
    /// Position in the lexicographically sorted support.
    label: usize,
    /// Position in the original dense tensor.
    index: usize,
    sign: i8,
};

const Leg = struct { id: usize, radix: usize, stride: usize };
const max_active = @bitSizeOf(usize) - 1;

const Search = struct {
    a: Allocator,
    active: []const Leg,
    symbols: []const Symbol,
    limits: Limits,
    projected: []usize,
    counts: []usize,
    chosen: [max_active]usize = undefined,
    choices: std.ArrayList(Choice) = .empty,
    nodes: usize = 0,

    fn step(self: *Search, depth: usize, start: usize, words: usize) !void {
        if (self.nodes == self.limits.max_nodes) return error.SearchBudgetExceeded;
        self.nodes += 1;
        const n = self.symbols.len;
        // Every word of a bijective extension must occur equally often
        // after deleting any of its coordinates.
        const copies = n / words;
        @memset(self.counts[0..words], 0);
        for (self.projected) |k| {
            self.counts[k] += 1;
            if (self.counts[k] > copies) return;
        }
        if (words == n) {
            if (self.choices.items.len >= self.limits.max_decoder_entries / n)
                return error.DecoderBudgetExceeded;
            const key = try self.a.dupe(usize, self.chosen[0..depth]);
            errdefer self.a.free(key);
            const inv = try self.a.alloc(usize, n);
            errdefer self.a.free(inv);
            for (self.projected, 0..) |k, j| inv[k] = j;
            try self.choices.append(self.a, .{ .legs = key, .inverse = inv });
            return;
        }
        // Only non-unit legs occur here. The depth is bounded by log₂
        // of the validated dense tensor length even for many unit legs.
        for (self.active[start..], start..) |leg, j| {
            if (copies % leg.radix != 0) continue;
            self.chosen[depth] = leg.id;
            for (self.projected, self.symbols) |*k, s| {
                k.* = k.* * leg.radix + (s.index / leg.stride) % leg.radix;
            }
            try self.step(depth + 1, j + 1, words * leg.radix);
            for (self.projected) |*k| k.* /= leg.radix;
        }
    }
};

/// Exhaustive independent of geometry. Equal projections from different
/// leg sets retain their own inverses. Legs of size one are omitted.
pub const Catalog = struct {
    allocator: Allocator,
    dims: []const usize,
    symbols: []const Symbol,
    choices: []const Choice,
    nodes: usize,

    pub fn init(a: Allocator, b: Tensor(i64), limits: Limits) !Catalog {
        if (try layout.size(b.dims) != b.data.len) return error.InvalidShape;
        var active: [max_active]Leg = undefined;
        var len: usize = 0;
        var stride = b.data.len;
        for (b.dims, 0..) |d, i| {
            if (d == 1) continue;
            stride /= d;
            active[len] = .{ .id = i, .radix = d, .stride = stride };
            len += 1;
        }
        const n = b.supportSize();
        if (n == 0) return error.EmptySupport;
        const symbols = try a.alloc(Symbol, n);
        errdefer a.free(symbols);
        var k: usize = 0;
        for (b.data, 0..) |v, i| {
            if (v == 0) continue;
            if (v != 1 and v != -1) return error.InvalidSign;
            symbols[k] = .{ .label = k, .index = i, .sign = @intCast(v) };
            k += 1;
        }
        const projected = try a.alloc(usize, n);
        defer a.free(projected);
        @memset(projected, 0);
        const counts = try a.alloc(usize, n);
        defer a.free(counts);
        var search = Search{
            .a = a,
            .active = active[0..len],
            .symbols = symbols,
            .limits = limits,
            .projected = projected,
            .counts = counts,
        };
        errdefer {
            for (search.choices.items) |c| c.release(a);
            search.choices.deinit(a);
        }
        try search.step(0, 0, 1);
        if (search.choices.items.len == 0) return error.NoDeterminingSet;
        const dims = try a.dupe(usize, b.dims);
        errdefer a.free(dims);
        return .{
            .allocator = a,
            .dims = dims,
            .symbols = symbols,
            .choices = try search.choices.toOwnedSlice(a),
            .nodes = search.nodes,
        };
    }

    pub fn deinit(self: *Catalog) void {
        const a = self.allocator;
        for (self.choices) |c| c.release(a);
        a.free(self.choices);
        a.free(self.symbols);
        a.free(self.dims);
        self.* = undefined;
    }

    /// Reconstruct the whole signed support word from just its incoming digits.
    pub fn decode(self: Catalog, choice: usize, digits: []const usize) !Symbol {
        if (choice >= self.choices.len) return error.InvalidIndex;
        const entry = self.choices[choice];
        if (digits.len != entry.legs.len) return error.InvalidShape;
        var key: usize = 0;
        for (entry.legs, digits) |i, v| {
            if (v >= self.dims[i]) return error.InvalidIndex;
            key = key * self.dims[i] + v;
        }
        return self.symbols[entry.inverse[key]];
    }

    /// Decode all projections on one basis word, including off the support.
    pub fn labels(self: Catalog, coords: []const usize, out: []usize) !i8 {
        if (out.len != self.choices.len) return error.InvalidShape;
        _ = try layout.encode(self.dims, coords);
        for (self.choices, out) |entry, *label| {
            var key: usize = 0;
            for (entry.legs) |i| key = key * self.dims[i] + coords[i];
            label.* = entry.inverse[key];
        }
        return self.symbols[out[0]].sign;
    }
};

/// Each choice has a single vector. The winning vector for a direction
/// selects the corresponding inverse table, with the first maximum on ties.
pub fn Polytope(comptime d: usize) type {
    if (d == 0) @compileError("Boundary flux needs a positive dimension.");
    const E = geom.Euclidean(d);
    const V = E.V;
    return struct {
        const Self = @This();
        catalog: Catalog,
        /// Centered at one common anchor. All choices have the same total
        /// weight log₂(support size), so this preserves winners and width.
        vectors: []const V,
        anchor: V,

        pub fn init(a: Allocator, b: Tensor(i64), x: []const V, limits: Limits) !Self {
            if (x.len != b.dims.len) return error.InvalidShape;
            try E.validate(x);
            var catalog = try Catalog.init(a, b, limits);
            errdefer catalog.deinit();
            const vectors = try a.alloc(V, catalog.choices.len);
            errdefer a.free(vectors);
            const first = catalog.choices[0].legs;
            const anchor = if (first.len == 0) E.origin else x[first[0]];
            for (catalog.choices, vectors) |entry, *v| {
                var total: V = E.origin;
                var c: V = E.origin;
                for (entry.legs) |i| {
                    const w = @log2(@as(f64, @floatFromInt(b.dims[i])));
                    const term = E.sub(E.scale(E.sub(x[i], anchor), w), c);
                    const next = E.add(total, term);
                    c = E.sub(E.sub(next, total), term);
                    total = next;
                }
                v.* = total;
            }
            try E.validate(vectors);
            return .{ .catalog = catalog, .vectors = vectors, .anchor = anchor };
        }

        pub fn deinit(self: *Self) void {
            self.catalog.allocator.free(self.vectors);
            self.catalog.deinit();
            self.* = undefined;
        }

        pub fn best(self: Self, g: V) !usize {
            return E.support(self.vectors, g);
        }

        pub fn incoming(self: Self, g: V) !Choice {
            return self.catalog.choices[try self.best(g)];
        }

        pub fn score(self: Self, g: V) !f64 {
            const j = try self.best(g);
            const w = @log2(@as(f64, @floatFromInt(self.catalog.symbols.len)));
            return finite(@mulAdd(f64, w, E.dot(self.anchor, g), E.dot(self.vectors[j], g)));
        }

        /// Closed geometric integration in one, two and three dimensions.
        pub fn value(self: Self, a: Allocator) !f64 {
            return switch (d) {
                1 => blk: {
                    const lo = try self.best(.{-1});
                    const hi = try self.best(.{1});
                    break :blk finite(self.vectors[hi][0] - self.vectors[lo][0]);
                },
                2 => geom.delta(a, self.vectors),
                3 => gaussian.spatialWidth(a, self.vectors),
                else => error.UseGridBounds,
            };
        }

        pub fn bounds(self: Self, a: Allocator, options: gaussian.grid.Options) !gaussian.grid.Bounds {
            return gaussian.grid.width(d, a, self.vectors, options);
        }
    };
}

/// Automatic flux maximization over all determining sets.
pub fn optimize(comptime d: usize, a: Allocator, b: Tensor(i64), x: []const [d]f64, limits: Limits) !Polytope(d) {
    return Polytope(d).init(a, b, x, limits);
}

test "all projections of a signed parity tensor and signed reconstruction" {
    const t = std.testing;
    const a = t.allocator;
    var b = try Tensor(i64).fromSlice(a, &.{ 2, 2, 2 }, &.{ 1, 0, 0, -1, 0, 1, 1, 0 });
    defer b.deinit();
    const pts = [_][2]f64{ .{ 0, 0 }, .{ 1, 0 }, .{ 0, 1 } };
    var p = try optimize(2, a, b, &pts, .{});
    defer p.deinit();
    try t.expectEqual(3, p.catalog.choices.len);
    try t.expectEqualSlices(usize, &.{ 1, 2 }, (try p.incoming(.{ 1, 1 })).legs);
    try t.expectApproxEqAbs(1 + @sqrt(2.0) / 2.0, try p.value(a), 1e-13);
    try t.expectEqual(@as(f64, 2), try p.score(.{ 1, 1 }));
    var coords: [3]usize = undefined;
    var labels: [3]usize = undefined;
    for (p.catalog.symbols) |s| {
        try layout.decode(b.dims, s.index, &coords);
        try t.expectEqual(s.sign, try p.catalog.labels(&coords, &labels));
        for (p.catalog.choices, labels, 0..) |entry, j, i| {
            try t.expectEqual(s.label, j);
            const u = try p.catalog.decode(i, &.{ coords[entry.legs[0]], coords[entry.legs[1]] });
            try t.expectEqual(s, u);
        }
    }
}

test "all nonempty binary supports on three legs agree with direct bijection checks" {
    const t = std.testing;
    const a = t.allocator;
    var b = try Tensor(i64).init(a, &.{ 2, 2, 2 });
    defer b.deinit();
    for (1..256) |pattern| {
        for (b.data, 0..) |*v, j| v.* = if (pattern & (@as(usize, 1) << @intCast(j)) == 0) 0 else if (j % 2 == 1) -1 else 1;
        var expected: [8]bool = undefined;
        var count: usize = 0;
        for (&expected, 0..) |*good, key| {
            var set: [3]usize = undefined;
            var n: usize = 0;
            for (0..3) |j| if (key & (@as(usize, 1) << @intCast(j)) != 0) {
                set[n] = j;
                n += 1;
            };
            good.* = try gaussian.determining(a, b, set[0..n]);
            count += @intFromBool(good.*);
        }
        if (count == 0) {
            try t.expectError(error.NoDeterminingSet, Catalog.init(a, b, .{}));
            continue;
        }
        var atlas = try Catalog.init(a, b, .{});
        defer atlas.deinit();
        try t.expectEqual(count, atlas.choices.len);
        for (atlas.choices) |choice| {
            var key: usize = 0;
            for (choice.legs) |j| key |= @as(usize, 1) << @intCast(j);
            try t.expect(expected[key]);
            expected[key] = false;
        }
    }
}

test "automatic flux of two wires has the sum of lengths in any coordinate system" {
    const t = std.testing;
    const a = t.allocator;
    var b = try Tensor(i64).init(a, &.{ 2, 2, 1, 2, 2 });
    defer b.deinit();
    for (0..2) |i| for (0..2) |j| {
        try b.set(&.{ i, j, 0, i, j }, if (i == j) 1 else -1);
    };
    inline for (.{ 1, 2, 3, 4 }) |d| {
        var x: [5][d]f64 = @splat(@splat(4));
        x[3][0] += 2;
        x[4][d - 1] -= 3;
        var p = try optimize(d, a, b, &x, .{});
        defer p.deinit();
        try t.expectEqual(4, p.catalog.choices.len);
        for (p.catalog.choices) |c| try t.expect(!layout.contains(c.legs, 2));
        if (d <= 3) try t.expectApproxEqAbs(5, try p.value(a), 1e-11) else try t.expectError(error.UseGridBounds, p.value(a));
        const bd = try p.bounds(a, .{ .half_intervals = 2 });
        try t.expectApproxEqAbs(5, bd.lower, 1e-11);
        try t.expectApproxEqAbs(5, bd.upper, 1e-11);
    }
}

test "mixed radix support, scalars, budget exits and malformed inputs" {
    const t = std.testing;
    const a = t.allocator;
    var b = try Tensor(i64).init(a, &.{ 2, 3, 6 });
    defer b.deinit();
    try t.expectError(error.EmptySupport, Catalog.init(a, b, .{}));
    for (0..6) |i| try b.set(&.{ i / 3, i % 3, 5 - i }, if (i == 5) -1 else 1);
    var c = try Catalog.init(a, b, .{});
    defer c.deinit();
    try t.expectEqual(2, c.choices.len);
    try t.expectEqualSlices(usize, &.{ 0, 1 }, c.choices[0].legs);
    try t.expectEqualSlices(usize, &.{2}, c.choices[1].legs);
    try t.expectEqual(try c.decode(0, &.{ 1, 2 }), try c.decode(1, &.{0}));
    try t.expectError(error.InvalidIndex, c.decode(1, &.{6}));
    try t.expectError(error.InvalidShape, c.decode(1, &.{}));
    try t.expectError(error.SearchBudgetExceeded, Catalog.init(a, b, .{ .max_nodes = c.nodes - 1 }));
    try t.expectError(error.DecoderBudgetExceeded, Catalog.init(a, b, .{ .max_decoder_entries = 11 }));
    b.data[0] = 2;
    try t.expectError(error.InvalidSign, Catalog.init(a, b, .{}));
    var s = try Tensor(i64).fromSlice(a, &.{}, &.{-1});
    defer s.deinit();
    var p = try optimize(3, a, s, &.{}, .{});
    defer p.deinit();
    try t.expectEqual(0, try p.value(a));
    try t.expectEqual(-1, (try p.catalog.decode(0, &.{})).sign);
}
