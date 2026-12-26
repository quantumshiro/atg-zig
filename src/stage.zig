//! Finite implementations of tagged and trivalent stages (§§11,14).
//! The bitonic verifier has one internal assignment on acceptance. It
//! introduces no new multiplicities into a signed tensor contraction.
const std = @import("std");
const math = std.math;
const wide = @import("wide.zig");
const alg = @import("algebra.zig");
const rtl = @import("routing.zig");
const programs = @import("program.zig");
const Gate = programs.Gate;
const Program = programs.Program;
const Allocator = std.mem.Allocator;
const layout = @import("layout.zig");
const Tensor = @import("tensor.zig").Tensor;

pub const Call = struct {
    tag: rtl.Tag,
    input: []const usize,
    output: []const usize,
    addresses: []const usize,
    enable: ?usize = null,
    fn validate(c: Call, bits: usize) !void {
        const w = try c.tag.volume();
        if (c.input.len != w or c.output.len != w or c.addresses.len != try math.mul(usize, try c.tag.len(), c.tag.height)) return error.InvalidShape;
        for ([_][]const usize{ c.input, c.output, c.addresses }) |list| for (list) |id| if (id >= bits) return error.InvalidIndex;
        if (c.enable) |e| if (e >= bits) return error.InvalidIndex;
    }
};

const Builder = struct {
    allocator: Allocator,
    bits: usize,
    gates: std.ArrayList(Gate) = .empty,
    fn fresh(b: *Builder) !usize {
        const id = b.bits;
        b.bits = try math.add(usize, id, 1);
        return id;
    }
    fn gate(b: *Builder, g: Gate) !void {
        try b.gates.append(b.allocator, g);
    }
    fn constant(b: *Builder, v: u1) !usize {
        const i = try b.fresh();
        try b.gate(.pin(i, v));
        return i;
    }
    fn combine(b: *Builder, i: usize, j: usize, comptime op: anytype) !usize {
        const y = try b.fresh();
        try b.gate(.binary(i, j, y, op));
        return y;
    }
    fn xor(b: *Builder, i: usize, j: usize) !usize {
        return b.combine(i, j, .xor);
    }
    fn both(b: *Builder, i: usize, j: usize) !usize {
        return b.combine(i, j, .@"and");
    }
    fn compareSwap(b: *Builder, x: []usize, y: []usize, g: usize, zero: usize) !void {
        // At each more significant unequal bit, overwrite the comparison.
        var gt = zero;
        var i = g;
        while (i > 0) {
            i -= 1;
            const neq = try b.xor(x[i], y[i]);
            gt = try b.xor(gt, try b.both(neq, try b.xor(gt, x[i])));
        }
        for (x, y) |*u, *v| {
            const mask = try b.both(gt, try b.xor(u.*, v.*));
            u.* = try b.xor(u.*, mask);
            v.* = try b.xor(v.*, mask);
        }
    }
    fn tag(b: *Builder, c: Call) !void {
        const n = try c.tag.len();
        const w = c.tag.width;
        const g: usize = c.tag.height;
        const stride = try math.add(usize, g, w);
        const records = try b.allocator.alloc(usize, try math.mul(usize, n, stride));
        defer b.allocator.free(records);
        const zero = try b.constant(0);
        const one = try b.constant(1);
        const disabled = if (c.enable) |e| try b.xor(one, e) else null;
        for (0..n) |i| {
            const row = records[i * stride ..][0..stride];
            @memcpy(row[0..g], c.addresses[i * g ..][0..g]);
            @memcpy(row[g..], c.output[i * w ..][0..w]);
            if (disabled) |off| {
                for (row[0..g], 0..) |v, j| {
                    const mismatched = if ((i >> @intCast(g - 1 - j)) & 1 == 1) try b.xor(v, one) else v;
                    try b.gate(.pin(try b.both(off, mismatched), 0));
                }
                for (c.input[i * w ..][0..w]) |v| try b.gate(.pin(try b.both(off, v), 0));
            }
        }
        var size: usize = 2;
        while (true) {
            var d = size / 2;
            while (d != 0) : (d /= 2) for (0..n) |i| {
                const j = i ^ d;
                if (j <= i) continue;
                const x = records[i * stride ..][0..stride];
                const y = records[j * stride ..][0..stride];
                if (i & size == 0) try b.compareSwap(x, y, g, zero) else try b.compareSwap(y, x, g, zero);
            };
            if (size == n) break;
            size *= 2;
        }
        for (0..n) |i| {
            const row = records[i * stride ..][0..stride];
            for (row[0..g], 0..) |v, j| try b.gate(.pin(v, @truncate(i >> @intCast(g - 1 - j))));
            for (row[g..], c.input[i * w ..][0..w]) |u, v| try b.gate(.equal(u, v));
        }
    }
    /// Replace every high fan-out by a chain of equality tensors. Keep pin
    /// names unchanged and use each new wire at exactly two incidences.
    fn finish(b: *Builder, pins: []const usize) !programs.Replicas {
        const a = b.allocator;
        const State = struct { current: usize, remaining: usize = 0, used: bool = false };
        const state = try a.alloc(State, b.bits);
        defer a.free(state);
        for (state, 0..) |*s, i| s.* = .{ .current = i };
        for (pins) |i| state[i].used = true;
        for (b.gates.items) |g| for (g.ids[0..g.arity]) |i| {
            state[i].remaining += 1;
        };
        const count = b.gates.items.len;
        for (0..count) |i| {
            var g = b.gates.items[i];
            for (g.ids[0..g.arity]) |*id| {
                const s = &state[id.*];
                if (!s.used or s.remaining == 1) {
                    id.* = s.current;
                } else {
                    const child = try b.fresh();
                    const next = try b.fresh();
                    try b.gate(.copy(s.current, child, next));
                    s.current = next;
                    id.* = child;
                }
                s.used = true;
                s.remaining -= 1;
            }
            b.gates.items[i] = g;
        }
        const owned = try a.dupe(usize, pins);
        errdefer a.free(owned);
        const gates = try b.gates.toOwnedSlice(a);
        errdefer a.free(gates);
        const p = Program{ .bits = b.bits, .pins = owned, .gates = gates };
        try p.validate(a);
        return .{ .allocator = a, .program = p };
    }
};

pub const Block = struct {
    hardware: Program,
    settings: []const usize = &.{},
    calls: []const Call = &.{},
    pub fn compile(block: Block, a: Allocator, values: []const u1) !programs.Replicas {
        const h = block.hardware;
        try h.validate(a);
        try layout.checkSet(h.bits, block.settings);
        if (block.settings.len != values.len) return error.InvalidShape;
        for (block.calls) |c| try c.validate(h.bits);
        var b = Builder{ .allocator = a, .bits = h.bits };
        defer b.gates.deinit(a);
        try b.gates.appendSlice(a, h.gates);
        for (values, block.settings) |v, i| try b.gate(.pin(i, v));
        for (block.calls) |c| try b.tag(c);
        return b.finish(h.pins);
    }
};

test "bitonic tagged-call elimination has a unique extension on every legal entry" {
    const a = std.testing.allocator;
    const pins = [_]usize{ 0, 1, 2, 3, 4, 5, 6 };
    const call = Call{ .tag = .{ .height = 1, .width = 1 }, .input = pins[0..2], .output = pins[2..4], .addresses = pins[4..6], .enable = 6 };
    const block = Block{ .hardware = .{ .bits = 7, .pins = &pins, .gates = &.{} }, .calls = &.{call} };
    var compiled = try block.compile(a, &.{});
    defer compiled.deinit();
    var y = try compiled.program.contract(a, true);
    defer y.deinit();
    var bits: [7]u1 = undefined;
    for (y.data, 0..) |value, i| {
        for (&bits, 0..) |*b, j| b.* = @truncate(i >> @intCast(6 - j));
        const accepted = try call.tag.acceptsBits(a, bits[0..2], bits[2..4], bits[4..6], bits[6] != 0);
        try std.testing.expectEqual(@as(i128, @intFromBool(accepted)), value);
    }
    try std.testing.expectEqual(9, y.supportSize());
}

pub const Descriptor = DescriptorType(i32);
pub const WideDescriptor = DescriptorType(i64);
fn DescriptorType(comptime E: type) type {
    return struct {
        exponent: E,
        negative: bool = false,
        /// Original factor number in each successive block slot.
        order: []const usize,
        settings: []const u1,
    };
}

pub const Stage = struct {
    factors: usize,
    pins_per_factor: usize,
    block: Block,
    pub fn evaluate(s: Stage, a: Allocator, descriptors: []const Descriptor) !Tensor(alg.Dyadic) {
        return s.evaluateWith(a, descriptors, null, false);
    }
    /// Charge local contractions, one product per block and one final
    /// addition per descriptor and output coordinate.
    pub fn evaluateWide(s: Stage, a: Allocator, descriptors: []const WideDescriptor, max_ops: u128) !wide.Tensor {
        var left = max_ops;
        return s.evaluateWideBudget(a, descriptors, &left);
    }
    pub fn evaluateWideBudget(s: Stage, a: Allocator, descriptors: []const WideDescriptor, left: *u128) !wide.Tensor {
        return s.evaluateWith(a, descriptors, left, true);
    }
    fn evaluateWith(s: Stage, a: Allocator, descriptors: anytype, left: ?*u128, comptime multi: bool) !(if (multi) wide.Tensor else Tensor(alg.Dyadic)) {
        const p = s.pins_per_factor;
        const pins = s.block.hardware.pins.len;
        if (p == 0 or pins == 0 or pins % p != 0 or s.factors == 0 or !math.isPowerOfTwo(s.factors)) return error.InvalidShape;
        const slots = pins / p;
        if (!math.isPowerOfTwo(slots) or s.factors % slots != 0) return error.InvalidShape;
        const blocks = s.factors / slots;
        const count = try math.mul(usize, s.factors, p);
        if (count >= @bitSizeOf(usize)) return error.Overflow;
        const dims = try a.alloc(usize, count);
        defer a.free(dims);
        @memset(dims, 2);
        if (multi) {
            const visits = try math.mul(u128, @as(u128, blocks) + 1, try math.mul(u128, descriptors.len, try layout.size(dims)));
            if (visits > left.?.*) return error.OperationBudgetExceeded;
            left.?.* -= visits;
        }
        var out = try (if (multi) wide.Tensor else Tensor(alg.Dyadic)).init(a, dims);
        errdefer out.deinit();
        const local = try a.alloc(if (multi) wide.Tensor else Tensor(i128), blocks);
        defer a.free(local);
        for (descriptors) |d| {
            try layout.permutation(s.factors, d.order);
            const stride = s.block.settings.len;
            if (d.settings.len != try math.mul(usize, stride, blocks)) return error.InvalidShape;
            var made: usize = 0;
            defer for (local[0..made]) |*t| t.deinit();
            for (local, 0..) |*t, b| {
                var compiled = try s.block.compile(a, d.settings[b * stride ..][0..stride]);
                defer compiled.deinit();
                t.* = if (multi) try compiled.program.contractWideBudget(a, false, left.?) else try compiled.program.contract(a, false);
                made += 1;
            }
            const mask = (@as(usize, 1) << @intCast(p)) - 1;
            for (out.data, 0..) |*sum, i| {
                var product = if (multi) try wide.Sum.fromInt(a, @as(u8, 1)) else alg.Dyadic.pow2(d.exponent);
                defer if (multi) product.deinit(a);
                if (!multi and d.negative) product = try product.neg();
                for (local, 0..) |t, b| {
                    var pos: usize = 0;
                    for (d.order[b * slots ..][0..slots]) |v| {
                        const digit = (i >> @intCast(count - (v + 1) * p)) & mask;
                        pos = (pos << @intCast(p)) | digit;
                    }
                    if (multi) {
                        const next = try product.mul(a, t.data[pos]);
                        product.deinit(a);
                        product = next;
                        if (product.signum() == 0) break;
                    } else {
                        product = try product.mul(try alg.Dyadic.init(t.data[pos], 0));
                        if (product.m == 0) break;
                    }
                }
                if (multi) try sum.appendShifted(a, product, d.exponent, d.negative) else sum.* = try sum.add(product);
            }
        }
        return out;
    }
};

test "descriptor permutations act on the original slots, settings are local" {
    const a = std.testing.allocator;
    const s = Stage{ .factors = 2, .pins_per_factor = 1, .block = .{ .hardware = .{ .bits = 2, .pins = &.{0}, .gates = &.{.equal(0, 1)} }, .settings = &.{1} } };
    var out = try s.evaluate(a, &.{ .{ .exponent = 3, .order = &.{ 0, 1 }, .settings = &.{ 1, 0 } }, .{ .exponent = -2, .order = &.{ 1, 0 }, .settings = &.{ 1, 0 } } });
    defer out.deinit();
    try std.testing.expectEqual(alg.Dyadic.pow2(3), out.data[2]);
    try std.testing.expectEqual(alg.Dyadic.pow2(-2), out.data[1]);
    try std.testing.expectEqual(2, out.supportSize());
}
test "word tags work beyond native integer sizes" {
    const tag = rtl.Tag{ .height = 1, .width = 257 };
    var x: [514]u1 = @splat(0);
    x[0] = 1;
    var y: [514]u1 = @splat(0);
    y[257] = 1;
    try std.testing.expect(try tag.acceptsBits(std.testing.allocator, &x, &y, &.{ 1, 0 }, true));
    y[513] = 1;
    try std.testing.expect(!try tag.acceptsBits(std.testing.allocator, &x, &y, &.{ 1, 0 }, true));
}

test "wide stage preserves both tails through signed block permutations" {
    const a = std.testing.allocator;
    const s = Stage{ .factors = 2, .pins_per_factor = 1, .block = .{ .hardware = .{ .bits = 2, .pins = &.{0}, .gates = &.{.equal(0, 1)} }, .settings = &.{1} } };
    const ds = [_]WideDescriptor{
        .{ .exponent = 1_000_000_000_000, .order = &.{ 0, 1 }, .settings = &.{ 1, 0 } },
        .{ .exponent = -1_000_000_000_000, .negative = true, .order = &.{ 1, 0 }, .settings = &.{ 1, 0 } },
    };
    var left: u128 = 10000;
    var out = try s.evaluateWideBudget(a, &ds, &left);
    defer out.deinit();
    try std.testing.expectEqual(1_000_000_000_000, out.data[2].valuation().?);
    try std.testing.expectEqual(-1_000_000_000_000, out.data[1].logFloor().?);
    try std.testing.expectEqual(-1, out.data[1].signum());
    try std.testing.expectError(error.OperationBudgetExceeded, s.evaluateWide(a, &ds, 9999 - left));
}
