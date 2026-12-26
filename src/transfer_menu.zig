//! Signed tensor products in §16.4. Each letter records which
//! truncation introduced it. Zero terms from overlapping masks are
//! omitted. Iteration uses O(t) memory without a fixed-width bitmask.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const alg = @import("algebra.zig");
const Q = alg.Rational;
const Tensor = @import("tensor.zig").Tensor;

pub const Menu = struct {
    t: u32,
    k: u32,
    /// Enable the first truncation by Y−T. The second truncation by
    /// T−V is always present.
    corrected: bool,

    fn checkGap(g: Q) !void {
        if (g.num <= 0 or g.num >= g.den) return error.InvalidGap;
    }

    /// k = ⌊g²t⌋. Wide intermediates avoid any binary64 tie near an integer.
    pub fn init(t: u32, g: Q, corrected: bool) !Menu {
        try checkGap(g);
        const num: u320 = @intCast(g.num);
        const den: u320 = @intCast(g.den);
        return .{ .t = t, .k = @intCast(num * num * t / (den * den)), .corrected = corrected };
    }

    pub fn validate(s: Menu) !void {
        if (s.k > s.t) return error.InvalidParameter;
    }

    fn choose(n: u32, k: u32) !usize {
        var z: usize = 1;
        for (0..@min(k, n - k)) |j| {
            const x = @as(u128, z) * (n - j);
            z = math.cast(usize, @divExact(x, j + 1)) orelse return error.Overflow;
        }
        return z;
    }

    /// ∑_{c,e≤k,c+e≤t} binom(t,c) binom(t−c,e) 2^(c+e).
    /// In the ordinary case only c=0 is included.
    pub fn count(s: Menu) !usize {
        try s.validate();
        if (s.k >= @bitSizeOf(usize)) return error.Overflow;
        const last: u32 = if (s.corrected) s.k else 0;
        var total: usize = 0;
        for (0..last + 1) |j| {
            const c: u32 = @intCast(j);
            const first = try choose(s.t, c);
            for (0..@min(s.k, s.t - c) + 1) |i| {
                const second = try choose(s.t - c, @intCast(i));
                const signs = try math.powi(usize, 2, c + i);
                total = try math.add(usize, total, try math.mul(usize, try math.mul(usize, first, second), signs));
            }
        }
        return total;
    }

    /// Paper bound 2^(2k) (∑_{j≤k} binom(t,j))².
    pub fn upperBound(s: Menu) !usize {
        try s.validate();
        if (s.k >= @bitSizeOf(usize) / 2) return error.Overflow;
        var sum: usize = 0;
        for (0..s.k + 1) |j| sum = try math.add(usize, sum, try choose(s.t, @intCast(j)));
        return math.mul(usize, try math.mul(usize, sum, sum), try math.powi(usize, 2, 2 * s.k));
    }

    pub fn exceptions(s: Menu) !u32 {
        try s.validate();
        return if (s.corrected) @min(s.t, s.k +| s.k) else s.k;
    }

    /// Each V costs w−g, and each T or Y costs at most w+1.
    pub fn upperPrice(s: Menu, w: Q, g: Q) !Q {
        try checkGap(g);
        const m = try s.exceptions();
        return (try (try w.sub(g)).mul(Q.int(s.t))).add(try (try Q.one.add(g)).mul(Q.int(m)));
    }

    pub fn savesHalfGap(s: Menu, g: Q) !bool {
        try checkGap(g);
        const m = try s.exceptions();
        const num: u192 = @intCast(g.num);
        const den: u192 = @intCast(g.den);
        return 2 * (num + den) * m <= num * s.t;
    }

    pub const Letter = enum {
        approximation,
        source,
        negative_approximation,
        target,
        negative_source,

        pub const Factor = enum { source, target, approximation };

        pub fn factor(x: Letter) Factor {
            return switch (x) {
                .approximation, .negative_approximation => .approximation,
                .source, .negative_source => .source,
                .target => .target,
            };
        }

        pub fn negative(x: Letter) bool {
            return x == .negative_approximation or x == .negative_source;
        }
    };

    pub const Product = struct {
        letters: []const Letter,
        corrections: u32,
        errors: u32,

        pub fn negative(p: Product) bool {
            var result = false;
            for (p.letters) |letter| if (letter.negative()) {
                result = !result;
            };
            return result;
        }

        pub fn expensive(p: Product) usize {
            var count_expensive: usize = 0;
            for (p.letters) |letter| count_expensive += @intFromBool(letter.factor() != .approximation);
            return count_expensive;
        }

        pub fn evaluate(p: Product, comptime K: type, a: Allocator, x: Tensor(K), y: ?Tensor(K), v: Tensor(K)) !Tensor(K) {
            if (!x.sameShape(v)) return error.InvalidShape;
            if (y) |target| if (!x.sameShape(target)) return error.InvalidShape;
            var value = try x.power(a, 0);
            errdefer value.deinit();
            for (p.letters) |letter| {
                const factor = switch (letter.factor()) {
                    .approximation => v,
                    .source => x,
                    .target => y orelse return error.MissingTarget,
                };
                const next = try value.product(a, factor);
                value.deinit();
                value = next;
            }
            if (p.negative()) for (value.data) |*z| {
                z.* = try alg.Ops(K).neg(z.*);
            };
            return value;
        }
    };

    pub const Iterator = struct {
        allocator: Allocator,
        spec: Menu,
        letters: []Letter,
        corrections: u32 = 0,
        errors: u32 = 0,
        state: enum { first, active, done } = .first,

        pub fn deinit(it: *Iterator) void {
            it.allocator.free(it.letters);
            it.* = undefined;
        }

        fn advance(it: *Iterator) bool {
            var j: usize = it.letters.len;
            while (j != 0) {
                j -= 1;
                const old = it.letters[j];
                switch (old) {
                    .approximation => {},
                    .source, .negative_approximation => it.errors -= 1,
                    .target, .negative_source => it.corrections -= 1,
                }
                const last = if (it.spec.corrected) Letter.negative_source else Letter.negative_approximation;
                for (@as(usize, @intFromEnum(old)) + 1..@as(usize, @intFromEnum(last)) + 1) |k| {
                    const next_letter: Letter = @enumFromInt(k);
                    switch (next_letter) {
                        .source, .negative_approximation => {
                            if (it.errors >= it.spec.k) continue;
                            it.errors += 1;
                        },
                        .target, .negative_source => {
                            if (it.corrections >= it.spec.k) continue;
                            it.corrections += 1;
                        },
                        .approximation => unreachable,
                    }
                    it.letters[j] = next_letter;
                    return true;
                }
                it.letters[j] = .approximation;
            }
            return false;
        }

        /// The letter slice is borrowed until the next call.
        pub fn next(it: *Iterator) ?Product {
            switch (it.state) {
                .first => it.state = .active,
                .active => if (!it.advance()) {
                    it.state = .done;
                    return null;
                },
                .done => return null,
            }
            return .{ .letters = it.letters, .corrections = it.corrections, .errors = it.errors };
        }
    };

    pub fn iterator(s: Menu, a: Allocator) !Iterator {
        try s.validate();
        const letters = try a.alloc(Letter, s.t);
        @memset(letters, .approximation);
        return .{ .allocator = a, .spec = s, .letters = letters };
    }

    /// Explicit sum for validation and small witnesses. The faster
    /// selectedPower routine works directly with truncated polynomials.
    pub fn evaluate(s: Menu, comptime K: type, a: Allocator, x: Tensor(K), y: ?Tensor(K), v: Tensor(K), max_terms: usize) !Tensor(K) {
        if (s.corrected != (y != null)) return error.InvalidTarget;
        if (try s.count() > max_terms) return error.TermLimit;
        var it = try s.iterator(a);
        defer it.deinit();
        var sum = try it.next().?.evaluate(K, a, x, y, v);
        errdefer sum.deinit();
        while (it.next()) |term| {
            var value = try term.evaluate(K, a, x, y, v);
            defer value.deinit();
            for (sum.data, value.data) |*z, u| z.* = try alg.Ops(K).add(z.*, u);
        }
        return sum;
    }
};

test "every signed product, both targets and independent truncations" {
    const check = std.testing;
    const a = check.allocator;
    const selectedPower = @import("transfer.zig").selectedPower;
    var x = try Tensor(i64).fromSlice(a, &.{ 2, 1 }, &.{ 3, -2 });
    defer x.deinit();
    var y = try Tensor(i64).fromSlice(a, &.{ 2, 1 }, &.{ 5, 1 });
    defer y.deinit();
    var v = try Tensor(i64).fromSlice(a, &.{ 2, 1 }, &.{ 2, 1 });
    defer v.deinit();
    for (0..4) |t| {
        for (0..t + 1) |k| {
            for ([_]bool{ false, true }) |corrected| {
                const menu = Menu{ .t = @intCast(t), .k = @intCast(k), .corrected = corrected };
                var it = try menu.iterator(a);
                defer it.deinit();
                var count: usize = 0;
                while (it.next()) |term| {
                    try check.expect(term.corrections <= k and term.errors <= k);
                    try check.expect(term.expensive() <= try menu.exceptions());
                    count += 1;
                }
                try check.expectEqual(null, it.next());
                try check.expectEqual(try menu.count(), count);
                try check.expect(count <= try menu.upperBound());
                if (t == 3 and k == 1) try check.expectEqual(@as(usize, if (corrected) 37 else 7), count);
                const target = if (corrected) y else null;
                var explicit = try menu.evaluate(i64, a, x, target, v, count);
                defer explicit.deinit();
                var compressed = try selectedPower(i64, a, x, target, v, @intCast(t), @intCast(k));
                defer compressed.deinit();
                try check.expect(explicit.eql(compressed));
                try check.expectError(error.TermLimit, menu.evaluate(i64, a, x, target, v, count - 1));
            }
        }
    }
}

test "large cutoff without a bitmask, exact price and bounded counts" {
    const check = std.testing;
    const g = try Q.init(1, 8);
    const m = try Menu.init(128, g, true);
    try check.expectEqual(2, m.k);
    try check.expectEqual(4, try m.exceptions());
    try check.expect(try m.savesHalfGap(g));
    try check.expectEqual(try Q.init(745, 2), try m.upperPrice(Q.int(3), g));
    const large = try Menu.init(1024, try Q.init(1, 4), true);
    try check.expectError(error.Overflow, large.count());
    try check.expectError(error.Overflow, large.upperBound());
    var it = try large.iterator(check.allocator);
    defer it.deinit();
    try check.expectEqual(1024, it.next().?.letters.len);
    try check.expect(!try large.savesHalfGap(try Q.init(1, 4)));
    const top = math.maxInt(i128);
    const almost = try Menu.init(4, try Q.init((top - 1) / 2, top), false);
    try check.expectEqual(0, almost.k);
    try check.expectError(error.InvalidGap, Menu.init(1, Q.one, false));
}
