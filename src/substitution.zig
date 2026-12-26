//! Lemma 9.2 for a finite sum of cut contractions. The underlying
//! trivalent program has output pins followed by every free cut end,
//! block by block. A group of k ends is the big-endian index of size 2^k.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const modular = @import("modular.zig");
const D = @import("algebra.zig").Dyadic;
const Tensor = @import("tensor.zig").Tensor;
const program = @import("program.zig");

pub const wide = @import("substitute_wide.zig");

pub const Block = struct {
    /// The cutoff weight q_i m_i. Rational weights may all be scaled to
    /// integers, provided the cutoffs are scaled by the same denominator.
    weight: usize,
    entries: Tensor(modular.Triple),
};
pub const Term = struct {
    exterior: program.Program,
    blocks: []const Block,
    exponent: i32,
};
pub const Limits = struct {
    window: program.Window,
    low_cap: usize,
    high_cap: usize,
    path_bits: u32,
};
pub const Result = struct {
    entries: Tensor(modular.Triple),
    max_paths: u128,

    pub fn deinit(self: *Result) void {
        self.entries.deinit();
        self.* = undefined;
    }
};

fn accumulate(x: *D, y: D, s: D) !void {
    x.* = try x.add(try y.mul(s));
}

fn indexCount(term: Term, output_bits: usize) !usize {
    var product: usize = 1;
    for (term.blocks) |block| {
        if (block.weight == 0) return error.InvalidParameter;
        for (block.entries.dims) |d| if (d == 0 or !math.isPowerOfTwo(d)) return error.NotBinary;
        product = try math.mul(usize, product, block.entries.data.len);
        for (block.entries.data) |entry| {
            const x = try entry.total();
            if (x.m != 0 and !x.eql(.one)) return error.InvalidDemand;
        }
    }
    if (term.exterior.pins.len != try math.add(usize, output_bits, math.log2_int(usize, product))) return error.InvalidShape;
    return product;
}

/// Evaluate with the low correction sets grouped first. Verify both
/// final error bounds and the unsigned path budget independently.
pub fn evaluate(a: Allocator, output_bits: usize, terms: []const Term, limits: Limits) !Result {
    if (terms.len == 0) return error.EmptySet;
    if (limits.window.level < 1 or limits.window.bottom >= limits.window.level) return error.InvalidPrecision;
    if (output_bits >= @bitSizeOf(usize)) return error.Overflow;
    const dims = try a.alloc(usize, output_bits);
    defer a.free(dims);
    @memset(dims, 2);
    var out = try Tensor(modular.Triple).init(a, dims);
    errdefer out.deinit();
    const paths = try a.alloc(u128, out.data.len);
    defer a.free(paths);
    @memset(paths, 0);
    for (terms) |term| {
        const count = try indexCount(term, output_bits);
        var signed = try term.exterior.contract(a, false);
        defer signed.deinit();
        var unsigned = try term.exterior.contract(a, true);
        defer unsigned.deinit();
        const factors = try a.alloc(modular.Factor, term.blocks.len);
        defer a.free(factors);
        for (out.data, paths, 0..) |*entry, *abs, i| {
            for (0..count) |j| {
                const pos = i * count + j;
                abs.* = try math.add(u128, abs.*, @intCast(unsigned.data[pos]));
                if (limits.path_bits < 128 and abs.* > (@as(u128, 1) << @intCast(limits.path_bits))) return error.PathBudgetExceeded;
                if (signed.data[pos] == 0) continue;
                const scalar = try D.init(signed.data[pos], term.exponent);
                var word = j;
                var k = term.blocks.len;
                var active = true;
                while (k != 0) {
                    k -= 1;
                    const block = term.blocks[k];
                    const table = block.entries.data;
                    const value = table[word % table.len];
                    factors[k] = .{ .entry = value, .width = block.weight };
                    if ((try value.total()).m == 0) active = false;
                    word /= table.len;
                }
                switch (limits.window.classify(term.exponent)) {
                    .low => if (active) {
                        entry.low = try entry.low.add(scalar);
                    },
                    .high => if (active) {
                        entry.high = try entry.high.add(scalar);
                    },
                    .keep => {
                        // Even a zero demand entry can have nonzero retained
                        // and discarded terms which cancel in the total.
                        const v = try modular.truncateProduct(a, factors, limits.low_cap, limits.high_cap);
                        try accumulate(&entry.z, v.z, scalar);
                        try accumulate(&entry.low, v.low, scalar);
                        try accumulate(&entry.high, v.high, scalar);
                    },
                }
            }
        }
    }
    for (out.data) |x| if (!x.valid(limits.window.level)) return error.Inaccurate;
    return .{ .entries = out, .max_paths = std.mem.max(u128, paths) };
}

test "weighted corrections, window discard and path count in one cut contraction" {
    const t = std.testing;
    const a = t.allocator;
    const x = modular.Triple{ .z = try D.init(-511, 0), .high = .pow2(9) };
    const y = modular.Triple{ .z = try D.init(63, -6), .low = .pow2(-6) };
    var first = try Tensor(modular.Triple).fromSlice(a, &.{ 2, 2 }, &.{ x, .zero, .zero, x });
    defer first.deinit();
    var second = try Tensor(modular.Triple).fromSlice(a, &.{ 2, 2 }, &.{ y, .zero, .zero, y });
    defer second.deinit();
    const p = program.Program{ .bits = 4, .gates = &.{}, .pins = &.{ 0, 1, 2, 3 } };
    const bs = &[_]Block{ .{ .weight = 2, .entries = first }, .{ .weight = 3, .entries = second } };
    const terms = &[_]Term{
        .{ .exterior = p, .blocks = bs, .exponent = 0 },
        .{ .exterior = p, .blocks = bs, .exponent = -24 },
        .{ .exterior = p, .blocks = bs, .exponent = 3 },
    };
    var limits = Limits{ .window = try program.Window.init(3, 6, 1, 0.25, 3, 2), .low_cap = 1, .high_cap = 1, .path_bits = 6 };
    var res = try evaluate(a, 0, terms, limits);
    defer res.deinit();
    const z = res.entries.data[0];
    try t.expectEqual(48, res.max_paths);
    try t.expect(z.z.eql(try D.init(-511 * 63, -4)));
    try t.expect(z.low.eql(try D.pow2(-4).add(.pow2(-22))));
    try t.expect((try z.total()).eql(try (try D.init(36, 0)).add(.pow2(-22))));
    limits.path_bits = 5;
    try t.expectError(error.PathBudgetExceeded, evaluate(a, 0, terms, limits));
}

test "cancelling paths count before signs are applied" {
    const a = std.testing.allocator;
    const p = program.Program{ .bits = 2, .pins = &.{0}, .gates = &.{.sign(1)} };
    const terms = &[_]Term{.{ .exterior = p, .blocks = &.{}, .exponent = 0 }};
    const limits = Limits{ .window = try program.Window.init(1, 1, 1, 1, 1, 0), .low_cap = 0, .high_cap = 0, .path_bits = 1 };
    var r = try evaluate(a, 1, terms, limits);
    defer r.deinit();
    try std.testing.expectEqual(2, r.max_paths);
    for (r.entries.data) |x| try std.testing.expect((try x.total()).eql(.zero));
}
