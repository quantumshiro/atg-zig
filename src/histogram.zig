//! §10.2. Ordered template selectors with prescribed multiplicities.
//! A fine type is a numbered term. Even identical terms keep distinct ids.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const energy = @import("energy.zig");
const Q = @import("algebra.zig").Rational;
const comb = @import("combinatorics.zig");

pub const Class = enum { ordinary, high, low };
pub const Kind = struct {
    class: Class,
    exponent: i32,
    /// Argument fields, excluding selector bits, in supply edge order.
    widths: []const usize,
};

pub const Catalog = struct {
    kinds: []const Kind,
    m: usize,
    selector_bits: usize,
    correction_bits: usize,

    fn number(self: Catalog, class: Class, stop: usize) usize {
        var n: usize = 0;
        for (self.kinds[0..stop]) |k| n += @intFromBool(k.class == class);
        return n;
    }
    pub fn validate(self: Catalog) !void {
        if (self.kinds.len == 0 or self.m == 0 or self.kinds[0].widths.len == 0) return error.InvalidShape;
        for (self.kinds) |k| {
            if (k.widths.len != self.kinds[0].widths.len) return error.InvalidShape;
            if (k.class != .ordinary) for (k.widths) |w| {
                if (w != 0) return error.NonemptyCorrection;
            };
        }
        const ordinary = self.number(.ordinary, self.kinds.len);
        if (math.log2_int_ceil(usize, try math.add(usize, ordinary, 2)) > self.selector_bits) return error.InsufficientBits;
        for ([_]Class{ .low, .high }) |c| {
            const count = self.number(c, self.kinds.len);
            if (count > 0 and math.log2_int_ceil(usize, count) > self.correction_bits) return error.InsufficientBits;
        }
    }
};

fn write(bits: []u1, value: usize) void {
    var n = value;
    var i = bits.len;
    while (i != 0) {
        i -= 1;
        bits[i] = @truncate(n);
        n >>= 1;
    }
    std.debug.assert(n == 0);
}

fn read(bits: []const u1) !usize {
    var n: usize = 0;
    for (bits) |b| n = try math.add(usize, try math.mul(usize, n, 2), b);
    return n;
}

/// Owns counts and widths, borrows the immutable catalog.
pub const Histogram = struct {
    allocator: Allocator,
    catalog: Catalog,
    counts: []usize,
    length: usize,
    selector: usize,
    exponent: i128,
    high: usize,
    low: usize,
    widths: []usize,

    pub fn init(a: Allocator, cat: Catalog, counts: []const usize) !Histogram {
        try cat.validate();
        if (cat.kinds.len != counts.len) return error.InvalidShape;
        const ws = try a.alloc(usize, cat.kinds[0].widths.len);
        errdefer a.free(ws);
        @memset(ws, 0);
        var n: usize = 0;
        var e: i128 = 0;
        var g: usize = 0;
        var l: usize = 0;
        for (cat.kinds, counts) |t, c| {
            n = try math.add(usize, n, c);
            e += @as(i128, t.exponent) * c;
            switch (t.class) {
                .ordinary => {},
                .low => l += c,
                .high => g += c,
            }
            for (ws, t.widths) |*total, w| total.* = try math.add(usize, total.*, try math.mul(usize, c, w));
        }
        const s = try math.add(usize, try math.mul(usize, cat.selector_bits, n), try math.mul(usize, cat.correction_bits, g + l));
        for (ws) |*w| w.* = try math.add(usize, w.*, s);
        const high = try math.mul(usize, cat.m, g);
        const low = try math.mul(usize, cat.m, l);
        return .{ .allocator = a, .catalog = cat, .counts = try a.dupe(usize, counts), .length = n, .selector = s, .exponent = e, .high = high, .low = low, .widths = ws };
    }
    pub fn deinit(self: *Histogram) void {
        self.allocator.free(self.counts);
        self.allocator.free(self.widths);
        self.* = undefined;
    }
    pub fn orders(self: Histogram) !usize {
        return comb.multinomial(self.counts);
    }
    /// Unrank the multiset permutations without first enumerating them.
    pub fn order(self: Histogram, a: Allocator, index: usize) ![]usize {
        if (index >= try self.orders()) return error.InvalidIndex;
        const counts = try a.dupe(usize, self.counts);
        defer a.free(counts);
        const seq = try a.alloc(usize, self.length);
        errdefer a.free(seq);
        var k = index;
        for (seq) |*id| {
            for (counts, 0..) |*c, i| {
                if (c.* == 0) continue;
                c.* -= 1;
                const size = try comb.multinomial(counts);
                if (k < size) {
                    id.* = i;
                    break;
                }
                k -= size;
                c.* += 1;
            } else return error.InvalidIndex;
        }
        return seq;
    }
    pub fn encode(self: Histogram, a: Allocator, seq: []const usize) ![]u1 {
        if (seq.len != self.length) return error.InvalidShape;
        const cat = self.catalog;
        const counts = try a.dupe(usize, self.counts);
        defer a.free(counts);
        const s = cat.selector_bits;
        const c = cat.correction_bits;
        const n = cat.number(.ordinary, cat.kinds.len);
        const code = try a.alloc(u1, self.selector);
        errdefer a.free(code);
        var offset: usize = 0;
        for (seq) |i| {
            if (i >= counts.len or counts[i] == 0) return error.WrongHistogram;
            counts[i] -= 1;
            const class = cat.kinds[i].class;
            const index = cat.number(class, i);
            write(code[offset..][0..s], switch (class) {
                .ordinary => index,
                .high => n,
                .low => n + 1,
            });
            offset += s;
            if (class != .ordinary) {
                write(code[offset..][0..c], index);
                offset += c;
            }
        }
        return code;
    }

    pub fn decode(self: Histogram, a: Allocator, code: []const u1) ![]usize {
        if (code.len != self.selector) return error.InvalidShape;
        const cat = self.catalog;
        const counts = try a.dupe(usize, self.counts);
        defer a.free(counts);
        const seq = try a.alloc(usize, self.length);
        errdefer a.free(seq);
        const s = cat.selector_bits;
        const c = cat.correction_bits;
        const n = cat.number(.ordinary, cat.kinds.len);
        var offset: usize = 0;
        for (seq) |*id| {
            if (code.len - offset < s) return error.InvalidCode;
            var index = try read(code[offset..][0..s]);
            offset += s;
            if (index > n + 1) return error.InvalidCode;
            const class: Class = if (index < n) .ordinary else if (index == n) .high else .low;
            if (class != .ordinary) {
                if (code.len - offset < c) return error.InvalidCode;
                index = try read(code[offset..][0..c]);
                offset += c;
            }
            for (cat.kinds, 0..) |kind, i| {
                if (kind.class != class) continue;
                if (index != 0) {
                    index -= 1;
                    continue;
                }
                if (counts[i] == 0) return error.WrongHistogram;
                counts[i] -= 1;
                id.* = i;
                break;
            } else return error.InvalidCode;
        }
        if (offset != code.len) return error.InvalidCode;
        return seq;
    }

    /// Check equality of the selector prefix on all edges of a connected
    /// supply and return the corresponding ordered types.
    pub fn verify(self: Histogram, a: Allocator, words: []const []const u1) ![]usize {
        if (words.len != self.widths.len) return error.InvalidShape;
        for (words, self.widths) |word, w| {
            if (word.len != w) return error.InvalidShape;
            if (!std.mem.eql(u1, word[0..self.selector], words[0][0..self.selector])) return error.SelectorMismatch;
        }
        return self.decode(a, words[0][0..self.selector]);
    }

    /// Exact tests of (10.2). No square root is rounded.
    pub fn energyBound(self: Histogram, edges: []const energy.Edge, norm2: Q, J: Q, C: Q) !bool {
        if (norm2.num < 0 or J.num <= 0 or C.num < 0) return error.InvalidParameter;
        if (self.length != try energy.repetitions(norm2, self.catalog.m)) return false;
        const f = Q.int(try math.add(usize, self.high, self.low));
        const m = Q.int(self.catalog.m);
        const gap = try f.sub(m);
        if (gap.num > 0 and (try gap.mul(gap)).order(norm2) == .gt) return false;
        const slack = try C.mul(try (try m.mul(m)).add(try f.mul(f)));
        const cap = try (try J.mul(norm2)).add(slack);
        return (try energy.widthEnergy(edges, self.widths)).order(cap) != .gt;
    }
};

test "fine types, repeated terms, correction weights and the ordered selector test" {
    const t = std.testing;
    const a = t.allocator;
    const cat = Catalog{ .m = 4, .selector_bits = 2, .correction_bits = 2, .kinds = &.{
        .{ .class = .ordinary, .exponent = 1, .widths = &.{ 1, 2 } },
        .{ .class = .ordinary, .exponent = 1, .widths = &.{ 1, 2 } },
        .{ .class = .low, .exponent = -7, .widths = &.{ 0, 0 } },
        .{ .class = .high, .exponent = 5, .widths = &.{ 0, 0 } },
    } };
    var h = try Histogram.init(a, cat, &.{ 2, 1, 1, 1 });
    defer h.deinit();
    try t.expectEqual(60, try h.orders());
    try t.expectEqual(1, h.exponent);
    try t.expectEqual(4, h.high);
    try t.expectEqual(4, h.low);
    try t.expectEqualSlices(usize, &.{ 17, 20 }, h.widths);
    for (0..60) |i| {
        const seq = try h.order(a, i);
        defer a.free(seq);
        const bits = try h.encode(a, seq);
        defer a.free(bits);
        var left: [17]u1 = @splat(1);
        var right: [20]u1 = @splat(0);
        @memcpy(left[0..14], bits);
        @memcpy(right[0..14], bits);
        const back = try h.verify(a, &.{ &left, &right });
        defer a.free(back);
        try t.expectEqualSlices(usize, seq, back);
        right[7] ^= 1;
        try t.expectError(error.SelectorMismatch, h.verify(a, &.{ &left, &right }));
    }
    try t.expectError(error.WrongHistogram, h.encode(a, &.{ 0, 1, 1, 2, 3 }));
    try t.expect(try h.energyBound(&energy.six.demand, Q.int(400), Q.int(2), Q.int(8)));
    try t.expect(!try h.energyBound(&energy.six.demand, Q.int(400), Q.int(2), Q.zero));
}
