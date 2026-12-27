//! §15 interval routing. Every destination bit uses two physical
//! copies. Consecutive selected ranks choose positions within a bundle.
//! Across bundles one fixed superconcentrator is shared by all positions.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const route = @import("routing.zig");
const sc = @import("feedback_concentrator.zig");

pub const Layout = struct {
    factors: usize,
    /// Number of bundles per factor, each with U₀ intervals of Q positions.
    bundles: usize,
    intervals: usize,
    quantum: usize,

    pub fn shape(l: Layout) !Shape {
        for ([_]usize{ l.factors, l.bundles, l.intervals, l.quantum }) |x|
            if (x == 0 or !math.isPowerOfTwo(x)) return error.InvalidDimension;
        const B = try math.mul(usize, l.factors, l.bundles);
        const n = try math.mul(usize, B, l.intervals);
        return .{ .bundle = try math.mul(usize, l.quantum, l.intervals), .bundles = B, .intervals = n, .bits = try math.mul(usize, n, l.quantum), .depth = math.log2_int(usize, l.factors), .switches = if (l.intervals == 1) 0 else try math.mul(usize, l.intervals / 2, 2 * @as(usize, math.log2_int(usize, l.intervals)) - 1) };
    }
};

pub const Shape = struct {
    bundle: usize,
    bundles: usize,
    intervals: usize,
    bits: usize,
    depth: usize,
    switches: usize,
};

pub const Hardware = struct {
    layout: Layout,
    size: Shape,
    network: sc.Network,

    pub fn init(a: A, l: Layout, limits: sc.Limits) !Hardware {
        const s = try l.shape();
        return .{ .layout = l, .size = s, .network = try .init(a, s.bundles, limits) };
    }
    pub fn deinit(h: *Hardware) void {
        h.network.deinit();
        h.* = undefined;
    }

    fn half(h: Hardware, depth: usize) sc.Network {
        return .{ .allocator = h.network.allocator, .n = h.size.bundles >> @intCast(depth), .levels = h.network.levels[depth..] };
    }

    pub fn controls(h: Hardware) !usize {
        const s = try h.layout.shape();
        if (!std.meta.eql(s, h.size) or s.bundles != h.network.n or
            h.network.levels.len != math.log2_int(usize, s.bundles)) return error.InvalidShape;
        var total: usize = 0;
        var copies: usize = 2;
        for (0..s.depth) |i| {
            const graph = h.half(i);
            const local = try math.mul(usize, graph.n, s.switches);
            const across = try math.mul(usize, h.layout.intervals, try graph.controls());
            total = try math.add(usize, total, try math.mul(usize, copies, try math.add(usize, local, across)));
            if (i + 1 < s.depth) copies = try math.mul(usize, 2, copies);
        }
        return total;
    }

    pub fn certify(h: Hardware, a: A, max_subsets: usize) !void {
        _ = try h.controls();
        try h.network.certify(a, max_subsets);
    }

    pub fn configure(h: Hardware, a: A, destination: []const usize) !Plan {
        const signals = try a.alloc(u1, try h.controls());
        errdefer a.free(signals);
        const order = try h.compile(a, .{ .write = .{ .destination = destination, .signals = signals } });
        errdefer a.free(order);
        const inverse = try a.alloc(usize, order.len);
        for (order, 0..) |i, j| inverse[i] = j;
        return .{ .allocator = a, .layout = h.layout, .order = order, .inverse = inverse, .controls = signals };
    }

    /// Recover the interval labels without the destination vector.
    pub fn replay(h: Hardware, a: A, signals: []const u1) ![]usize {
        if (signals.len != try h.controls()) return error.InvalidControls;
        return h.compile(a, .{ .read = signals });
    }

    const Mode = union(enum) {
        write: struct { destination: []const usize, signals: []u1 },
        read: []const u1,
    };

    fn compile(h: Hardware, a: A, mode: Mode) ![]usize {
        try h.network.check(a);
        const T = h.layout.factors;
        const U = h.layout.intervals;
        const S = h.size;
        const n = S.intervals;
        if (mode == .write) {
            const dest = mode.write.destination;
            if (dest.len != n) return error.InvalidShape;
            const counts = try a.alloc(usize, T);
            defer a.free(counts);
            @memset(counts, 0);
            for (dest) |d| {
                if (d >= T) return error.InvalidDestination;
                counts[d] += 1;
            }
            for (counts) |v| if (v != n / T) return error.Unbalanced;
        }
        var order = try a.alloc(usize, n);
        errdefer a.free(order);
        var next = try a.alloc(usize, n);
        defer a.free(next);
        for (order, 0..) |*v, i| v.* = i;
        const tmp = try a.alloc(usize, n);
        defer a.free(tmp);
        const tags = try a.alloc(usize, U);
        defer a.free(tags);
        const local = try a.alloc(bool, S.switches);
        defer a.free(local);
        const left = try a.alloc(bool, S.bundles);
        defer a.free(left);
        const right = try a.alloc(bool, S.bundles);
        defer a.free(right);
        var k: usize = 0;
        var groups: usize = 1;
        for (0..S.depth) |depth| {
            const net = h.half(depth);
            const B = net.n;
            const span = B * U;
            const mask = T / groups / 2;
            const block = try net.controls();
            for (0..groups) |g| for (0..2) |side| {
                const chunk = order[g * span ..][0..span];
                var rank: usize = 0;
                for (0..B) |b| {
                    const row = tmp[b * U ..][0..U];
                    @memcpy(row, chunk[b * U ..][0..U]);
                    switch (mode) {
                        .write => |w| {
                            @memset(tags, U);
                            for (row, 0..) |v, i| if ((w.destination[v] & mask != 0) == (side == 1)) {
                                tags[rank % U] = i;
                                rank += 1;
                            };
                            var fill: usize = 0;
                            for (tags) |*v| if (v.* == U) {
                                while (fill < U and ((w.destination[row[fill]] & mask != 0) == (side == 1))) fill += 1;
                                if (fill == U) return error.InvalidDestination;
                                v.* = fill;
                                fill += 1;
                            };
                            if (U > 1) {
                                var r = try route.Route.init(a, tags);
                                defer r.deinit();
                                for (r.switches, w.signals[k..][0..S.switches]) |bit, *out| out.* = @intFromBool(bit);
                                try r.apply(usize, row);
                            }
                        },
                        .read => |bits| if (U > 1) {
                            for (local, bits[k..][0..S.switches]) |*v, x| v.* = x != 0;
                            const r = route.Route{ .allocator = a, .n = U, .height = math.log2_int(usize, U), .switches = local };
                            try r.apply(usize, row);
                        },
                    }
                    k += S.switches;
                }
                for (right[0..B], 0..) |*v, i| v.* = i / (B / 2) == side;
                for (0..U) |j| {
                    var paths: ?sc.Paths = null;
                    defer if (paths) |*v| v.deinit();
                    const chosen: []const ?usize = switch (mode) {
                        .write => |w| take: {
                            for (left[0..B], 0..) |*v, i| v.* = (w.destination[tmp[i * U + j]] & mask != 0) == (side == 1);
                            paths = try net.connect(a, left[0..B], right[0..B]);
                            try paths.?.write(net, w.signals[k..][0..block]);
                            break :take paths.?.order;
                        },
                        .read => |bits| try net.replay(a, bits[k..][0..block]),
                    };
                    defer if (mode == .read) a.free(chosen);
                    for (right[0..B], chosen, 0..) |on, v, i| {
                        if (on != (v != null)) return error.InvalidControls;
                        if (v) |source| next[g * span + i * U + j] = tmp[source * U + j];
                    }
                    k += block;
                }
            };
            std.mem.swap([]usize, &order, &next);
            groups *= 2;
        }
        if (k != try h.controls()) return error.InvalidControls;
        const used = try a.alloc(bool, n);
        defer a.free(used);
        @memset(used, false);
        for (order, 0..) |i, j| {
            if (i >= n or used[i]) return error.InvalidControls;
            if (mode == .write and mode.write.destination[i] != j / (n / T)) return error.InvalidDestination;
            used[i] = true;
        }
        return order;
    }
};

pub const Plan = struct {
    allocator: A,
    layout: Layout,
    /// Factor-major output to original interval number, and its inverse.
    order: []usize,
    inverse: []usize,
    controls: []u1,

    pub fn deinit(p: *Plan) void {
        p.allocator.free(p.order);
        p.allocator.free(p.inverse);
        p.allocator.free(p.controls);
        p.* = undefined;
    }

    pub fn verify(p: Plan, a: A, h: Hardware, destination: []const usize) !void {
        var expected = try h.configure(a, destination);
        defer expected.deinit();
        if (!std.meta.eql(p.layout, h.layout) or !std.mem.eql(usize, p.order, expected.order) or
            !std.mem.eql(usize, p.inverse, expected.inverse) or !std.mem.eql(u1, p.controls, expected.controls))
            return error.InvalidControls;
        const actual = try h.replay(a, p.controls);
        defer a.free(actual);
        if (!std.mem.eql(usize, p.order, actual)) return error.InvalidControls;
    }

    /// Both ends of a rail may be packed as a single payload [2]u1.
    pub fn routeRows(p: Plan, comptime T: type, a: A, payload: []const T) ![]T {
        const s = try p.layout.shape();
        if (payload.len != s.bits or p.order.len != s.intervals or p.inverse.len != s.intervals) return error.InvalidShape;
        const q = p.layout.quantum;
        const result = try a.alloc(T, s.bits);
        errdefer a.free(result);
        for (p.order, 0..) |i, j| {
            if (i >= p.inverse.len or p.inverse[i] != j) return error.InvalidControls;
            @memcpy(result[j * q ..][0..q], payload[i * q ..][0..q]);
        }
        return result;
    }
};

/// One nonzero control location per interval is allowed. Check the
/// padding before the first XOR displacement.
pub fn broadcast(signals: []u1, quantum: usize) !void {
    if (quantum == 0 or !math.isPowerOfTwo(quantum) or signals.len % quantum != 0) return error.InvalidShape;
    for (signals, 0..) |x, i| if (x != 0 and i % quantum != 0) return error.InvalidPadding;
    var stride: usize = 1;
    while (stride < quantum) : (stride *= 2) {
        for (signals, 0..) |*x, i| if (i & stride == 0) {
            const y = x.* | signals[i ^ stride];
            x.* = y;
            signals[i ^ stride] = y;
        };
    }
}

/// Each consecutive H×H square exchanges equal row and lane bits.
/// Applying the same layers twice recovers the factor rows.
pub fn transpose(comptime T: type, data: []T, h: usize) !void {
    if (h == 0 or !math.isPowerOfTwo(h)) return error.InvalidDimension;
    const area = try math.mul(usize, h, h);
    if (data.len % area != 0) return error.InvalidShape;
    var stride: usize = 1;
    while (stride < h) : (stride *= 2) {
        for (data, 0..) |*x, i| if (i & stride == 0 and (i / h) & stride != 0)
            std.mem.swap(T, x, &data[i ^ (stride * h) ^ stride]);
    }
}

test "recursive rank residues with repeated destinations preserve full rail pairs" {
    const t = std.testing;
    const a = t.allocator;
    const l = Layout{ .factors = 4, .bundles = 2, .intervals = 4, .quantum = 2 };
    var h = try Hardware.init(a, l, .{});
    defer h.deinit();
    try h.certify(a, 0);
    var dest: [32]usize = undefined;
    for (&dest, 0..) |*v, i| v.* = i / 8;
    var gen = std.Random.DefaultPrng.init(0x1501);
    gen.random().shuffle(usize, &dest);
    var p = try h.configure(a, &dest);
    defer p.deinit();
    try p.verify(a, h, &dest);
    var values: [64][2]usize = undefined;
    for (&values, 0..) |*v, i| v.* = .{ i, i * i + 1 };
    const out = try p.routeRows([2]usize, a, &values);
    defer a.free(out);
    for (out, 0..) |v, i| {
        try t.expectEqual(values[v[0]], v);
        try t.expectEqual(dest[v[0] / 2], i / 16);
        try t.expectEqual(i % 2, v[0] % 2);
    }
    p.controls[0] ^= 1;
    try t.expectError(error.InvalidControls, p.verify(a, h, &dest));
    dest[0] ^= 1;
    try t.expectError(error.Unbalanced, h.configure(a, &dest));
}

test "rank modulus one and transpose of two complete SIMD groups" {
    const t = std.testing;
    const a = t.allocator;
    var h = try Hardware.init(a, .{ .factors = 2, .bundles = 2, .intervals = 1, .quantum = 1 }, .{});
    defer h.deinit();
    var p = try h.configure(a, &.{ 1, 0, 0, 1 });
    defer p.deinit();
    try p.verify(a, h, &.{ 1, 0, 0, 1 });
    var signal = [_]u1{ 1, 0, 0, 0, 0, 0, 0, 0 };
    try broadcast(&signal, 4);
    try t.expectEqualSlices(u1, &.{ 1, 1, 1, 1, 0, 0, 0, 0 }, &signal);
    try t.expectError(error.InvalidPadding, broadcast(&signal, 4));
    var rows: [32]usize = undefined;
    for (&rows, 0..) |*v, i| v.* = i;
    try transpose(usize, &rows, 4);
    for (rows, 0..) |v, i| try t.expectEqual(i / 16 * 16 + (i % 4) * 4 + (i / 4 % 4), v);
    try transpose(usize, &rows, 4);
    for (rows, 0..) |v, i| try t.expectEqual(i, v);
}
