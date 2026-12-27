//! Fixed SIMD fabric for the final block permutations in §14.
//! External labels and internal addresses both put the replica in
//! the low bits. One control exchanges the whole P-bit lane.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const routing = @import("routing.zig");
const layout = @import("layout.zig");
const Descriptor = @import("stage.zig").WideDescriptor;

pub const Layer = union(enum) {
    replica: usize,
    vertex: usize,
};

pub const Fabric = struct {
    factors: usize,
    slots: usize,
    replicas: usize,

    pub fn init(factors: usize, slots: usize, replicas: usize) !Fabric {
        const f = Fabric{ .factors = factors, .slots = slots, .replicas = replicas };
        try f.check();
        return f;
    }

    fn check(f: Fabric) !void {
        if (f.factors == 0 or f.slots == 0 or f.replicas == 0 or
            !math.isPowerOfTwo(f.factors) or !math.isPowerOfTwo(f.slots) or
            !math.isPowerOfTwo(f.replicas) or f.factors / f.slots < f.replicas) return error.InvalidShape;
    }

    fn depth(f: Fabric) usize {
        return if (f.factors <= 1) 0 else 2 * @as(usize, math.log2_int(usize, f.factors)) - 1;
    }

    pub fn switches(f: Fabric) !usize {
        try f.check();
        return math.mul(usize, f.depth(), f.factors / 2);
    }

    /// Number of bit selections in the fixed network, both outputs per switch.
    pub fn selections(f: Fabric, width: usize) !u128 {
        if (width == 0) return error.InvalidShape;
        return 2 * @as(u128, try f.switches()) * width;
    }

    pub fn layer(f: Fabric, j: usize) !Layer {
        try f.check();
        if (j >= f.depth()) return error.InvalidIndex;
        const mask = @as(usize, 1) << @intCast(@min(j, f.depth() - 1 - j));
        return if (mask < f.replicas) .{ .replica = mask } else .{ .vertex = mask / f.replicas };
    }

    pub fn address(f: Fabric, slot: usize) !usize {
        try f.check();
        if (slot >= f.factors) return error.InvalidIndex;
        const block = slot / f.slots;
        const vertex = (block / f.replicas) * f.slots + slot % f.slots;
        return vertex * f.replicas + block % f.replicas;
    }

    pub fn slotAt(f: Fabric, address_: usize) !usize {
        try f.check();
        if (address_ >= f.factors) return error.InvalidIndex;
        const vertex = address_ / f.replicas;
        const block = (vertex / f.slots) * f.replicas + address_ % f.replicas;
        return block * f.slots + vertex % f.slots;
    }

    pub fn configure(f: Fabric, a: A, order: []const usize) ![]bool {
        try f.check();
        if (order.len != f.factors) return error.InvalidShape;
        if (order.len == 1) {
            if (order[0] != 0) return error.InvalidPermutation;
            return a.alloc(bool, 0);
        }
        const tags = try a.alloc(usize, f.factors);
        defer a.free(tags);
        for (order, 0..) |x, i| tags[try f.address(i)] = x;
        const route = try routing.Route.init(a, tags);
        return route.switches;
    }

    /// Operate on physical addresses. Width may exceed the host word size.
    pub fn apply(f: Fabric, comptime D: type, controls: []const bool, width: usize, rows: []D) !void {
        if (controls.len != try f.switches() or width == 0 or
            rows.len != try math.mul(usize, f.factors, width)) return error.InvalidShape;
        for (0..f.depth()) |j| {
            const step = switch (try f.layer(j)) {
                .replica => |v| v,
                .vertex => |v| v * f.replicas,
            };
            const half = f.factors / 2;
            for (controls[j * half ..][0..half], 0..) |swap, k| {
                if (!swap) continue;
                const x = k / step * 2 * step + k % step;
                const y = x ^ step;
                for (rows[x * width ..][0..width], rows[y * width ..][0..width]) |*u, *v| std.mem.swap(D, u, v);
            }
        }
    }

    pub fn verify(f: Fabric, a: A, order: []const usize, controls: []const bool) !void {
        try f.check();
        if (order.len != f.factors) return error.InvalidShape;
        const seen = try layout.mask(a, f.factors, order);
        defer a.free(seen);
        const data = try a.alloc(usize, f.factors);
        defer a.free(data);
        for (data, 0..) |*x, i| x.* = i;
        try f.apply(usize, controls, 1, data);
        for (order, 0..) |x, i| if (data[try f.address(i)] != x) return error.InvalidSwitches;
    }

    /// Flatten the descriptor settings in descriptor-major order.
    pub fn configurations(f: Fabric, a: A, terms: []const Descriptor) ![]bool {
        const m = try f.switches();
        const bits = try a.alloc(bool, try math.mul(usize, m, terms.len));
        errdefer a.free(bits);
        for (terms, 0..) |desc, i| {
            const config = try f.configure(a, desc.order);
            defer a.free(config);
            @memcpy(bits[i * m ..][0..m], config);
        }
        return bits;
    }
};

test "one switch setting carries every bit and the replica index is low" {
    const t = std.testing;
    const a = t.allocator;
    const f = try Fabric.init(8, 2, 2);
    const order = [_]usize{ 7, 4, 0, 2, 1, 3, 6, 5 };
    const second = [_]usize{ 0, 1, 2, 3, 4, 5, 6, 7 };
    const bits = try f.configurations(a, &.{
        .{ .exponent = 2, .order = &order, .settings = &.{} },
        .{ .exponent = 3, .order = &second, .settings = &.{} },
    });
    defer a.free(bits);
    const m = try f.switches();
    try t.expectEqual(20, m);
    try t.expectEqual(5160, try f.selections(129));
    try f.verify(a, &order, bits[0..m]);
    try f.verify(a, &second, bits[m..]);
    try t.expectEqual(1, (try f.layer(0)).replica);
    try t.expectEqual(2, (try f.layer(2)).vertex);
    var rows: [8 * 129]u16 = undefined;
    for (&rows, 0..) |*x, i| x.* = @intCast(i);
    try f.apply(u16, bits[0..m], 129, &rows);
    for (order, 0..) |src, i| {
        const addr = try f.address(i);
        try t.expectEqual(i, try f.slotAt(addr));
        try t.expectEqual(i / 2 % 2, addr % 2);
        for (rows[addr * 129 ..][0..129], 0..) |x, k| try t.expectEqual(src * 129 + k, x);
    }
    bits[0] = !bits[0];
    try t.expectError(error.InvalidSwitches, f.verify(a, &order, bits[0..m]));
    try t.expectError(error.InvalidShape, Fabric.init(8, 4, 4));
    const single = try Fabric.init(1, 1, 1);
    try single.verify(a, &.{0}, &.{});
}
