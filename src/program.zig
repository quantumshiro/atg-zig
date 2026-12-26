//! Binary trivalent programs (§9). Variable numbers are wire identifiers.
//! A local table's first index is the most significant bit.
const std = @import("std");
const net = @import("network.zig");
const Tensor = @import("tensor.zig").Tensor;
const layout = @import("layout.zig");
const alg = @import("algebra.zig");
const modular = @import("modular.zig");
const Allocator = std.mem.Allocator;
const math = std.math;
const D = alg.Dyadic;

pub const Gate = struct {
    ids: [3]usize = @splat(0),
    arity: u2,
    data: [8]i8 = @splat(0),

    /// Index i of a gate is the variable ids[i]. Scalar tables are allowed.
    pub fn init(ids: []const usize, data: []const i8) !Gate {
        if (ids.len > 3 or data.len != @as(usize, 1) << @intCast(ids.len)) return error.InvalidGate;
        for (data) |x| if (x < -1 or x > 1) return error.InvalidGate;
        var g = Gate{ .arity = @intCast(ids.len) };
        @memcpy(g.ids[0..ids.len], ids);
        @memcpy(g.data[0..data.len], data);
        return g;
    }
    pub fn pin(i: usize, bit: u1) Gate {
        return init(&.{i}, if (bit == 0) &.{ 1, 0 } else &.{ 0, 1 }) catch unreachable;
    }
    pub fn equal(i: usize, j: usize) Gate {
        return init(&.{ i, j }, &.{ 1, 0, 0, 1 }) catch unreachable;
    }
    pub fn copy(i: usize, j: usize, k: usize) Gate {
        return init(&.{ i, j, k }, &.{ 1, 0, 0, 0, 0, 0, 0, 1 }) catch unreachable;
    }
    pub fn sign(i: usize) Gate {
        return init(&.{i}, &.{ 1, -1 }) catch unreachable;
    }
    pub fn binary(i: usize, j: usize, out: usize, op: enum { xor, @"and", @"or" }) Gate {
        var table: [8]i8 = @splat(0);
        for (0..4) |n| {
            const x = n / 2;
            const y = n % 2;
            const z = switch (op) {
                .xor => x ^ y,
                .@"and" => x & y,
                .@"or" => x | y,
            };
            table[2 * n + z] = 1;
        }
        return init(&.{ i, j, out }, &table) catch unreachable;
    }
};

pub const Program = struct {
    bits: usize,
    pins: []const usize,
    gates: []const Gate,

    /// A pin has at most one local incidence, an internal variable at most
    /// two. Unconstrained or singly incident bits are summed as free ends.
    pub fn validate(p: Program, a: Allocator) !void {
        try layout.checkSet(p.bits, p.pins);
        const degrees = try a.alloc(u8, p.bits);
        defer a.free(degrees);
        @memset(degrees, 0);
        for (p.pins) |i| degrees[i] = 1;
        for (p.gates) |g| {
            for (g.ids[0..g.arity]) |i| {
                if (i >= p.bits) return error.InvalidIndex;
                if (degrees[i] == 2) return error.TooManyIncidences;
                degrees[i] += 1;
            }
            for (g.data[0 .. @as(usize, 1) << g.arity]) |x| if (x < -1 or x > 1) return error.InvalidGate;
        }
    }

    /// With unsigned_paths=true, count accepting assignments before cancellation.
    pub fn contract(p: Program, a: Allocator, unsigned_paths: bool) !Tensor(i128) {
        try p.validate(a);
        const dims = try a.alloc(usize, p.bits);
        defer a.free(dims);
        @memset(dims, 2);
        const tables = try a.alloc([8]i128, p.gates.len);
        defer a.free(tables);
        const factors = try a.alloc(net.Factor(i128), p.gates.len);
        defer a.free(factors);
        for (p.gates, tables, factors) |*g, *table, *factor| {
            const n = @as(usize, 1) << g.arity;
            for (g.data[0..n], table[0..n]) |x, *v| v.* = if (unsigned_paths) @as(i128, @abs(x)) else x;
            factor.* = .{ .variables = g.ids[0..g.arity], .data = table[0..n] };
        }
        return (net.Network(i128){ .dims = dims, .factors = factors, .outputs = p.pins }).contract(a);
    }

    /// XOR translation on the second incidence of each internal wire.
    /// Zero shifts give the independent replicated computation, pin-major.
    pub fn replicate(p: Program, a: Allocator, lanes: usize, shifts: []const usize) !Replicas {
        try p.validate(a);
        if (shifts.len != p.bits or !math.isPowerOfTwo(lanes) or lanes == 0) return error.InvalidShape;
        for (shifts, 0..) |s, i| if (s >= lanes or (s != 0 and layout.contains(p.pins, i))) return error.InvalidShift;
        const bits = try math.mul(usize, p.bits, lanes);
        const pins = try a.alloc(usize, try math.mul(usize, p.pins.len, lanes));
        errdefer a.free(pins);
        for (p.pins, 0..) |v, i| for (0..lanes) |lane| {
            pins[i * lanes + lane] = v * lanes + lane;
        };
        const gates = try a.alloc(Gate, try math.mul(usize, p.gates.len, lanes));
        errdefer a.free(gates);
        const seen = try a.alloc(u8, p.bits);
        defer a.free(seen);
        @memset(seen, 0);
        for (p.gates, 0..) |g, i| {
            @memset(gates[i * lanes ..][0..lanes], g);
            for (g.ids[0..g.arity], 0..) |v, j| {
                const delta = if (seen[v] == 1) shifts[v] else 0;
                for (0..lanes) |lane| gates[i * lanes + lane].ids[j] = v * lanes + (lane ^ delta);
                seen[v] += 1;
            }
        }
        for (seen, shifts) |count, s| if (s != 0 and count != 2) return error.InvalidShift;
        return .{ .allocator = a, .program = .{ .bits = bits, .pins = pins, .gates = gates } };
    }
};

pub const Replicas = struct {
    allocator: Allocator,
    program: Program,
    pub fn deinit(r: *Replicas) void {
        r.allocator.free(r.program.pins);
        r.allocator.free(r.program.gates);
        r.* = undefined;
    }
};
pub const Descriptor = struct {
    program: Program,
    exponent: i32,
};

/// Precision schedule in Lemma 9.2, with bU integral.
pub const Window = struct {
    level: i32,
    bottom: i64,
    low_rate: u32,
    high_rate: u32,

    pub fn init(z: i32, u: u32, b: f64, delta: f64, max_weight: f64, template_constant: f64) !Window {
        const finite = alg.Ops(f64).check;
        if (z < 1 or u == 0 or try finite(b) <= 0 or try finite(delta) <= 0 or try finite(max_weight) <= 0 or
            try finite(template_constant) < 0) return error.InvalidParameter;
        const scale: f64 = @floatFromInt(u);
        if (@as(f64, @floatFromInt(z)) > b * scale) return error.InvalidPrecision;
        const low = @ceil((5 * b + 1) * max_weight / delta);
        const high = @ceil(((low + template_constant) * b + 3 * b + 2) * max_weight / delta);
        const bottom = -@as(f64, @floatFromInt(z)) - (b + 2) * scale;
        if (!math.isFinite(high) or high > math.maxInt(u32) or low > math.maxInt(u32) or bottom < math.minInt(i64))
            return error.Overflow;
        return .{ .level = z, .bottom = @intFromFloat(@ceil(bottom)), .low_rate = @intFromFloat(low), .high_rate = @intFromFloat(high) };
    }
    pub fn classify(w: Window, exponent: i32) enum { low, keep, high } {
        return if (exponent < w.bottom) .low else if (exponent >= w.level) .high else .keep;
    }
};
/// Execute the descriptor sum and split it by exponent. The actual discarded
/// low sum is checked entrywise, so an invalid path budget cannot pass silently.
pub fn evaluate(a: Allocator, terms: []const Descriptor, window: Window) !Tensor(modular.Triple) {
    if (terms.len == 0) return error.EmptySet;
    if (window.level < 1) return error.InvalidPrecision;
    const dims = try a.alloc(usize, terms[0].program.pins.len);
    defer a.free(dims);
    @memset(dims, 2);
    var out = try Tensor(modular.Triple).init(a, dims);
    errdefer out.deinit();
    for (terms) |term| {
        if (term.program.pins.len != dims.len) return error.InvalidShape;
        var t = try term.program.contract(a, false);
        defer t.deinit();
        for (t.data, out.data) |x, *result| {
            const coeff = try D.init(x, term.exponent);
            const dest = switch (window.classify(term.exponent)) {
                .low => &result.low,
                .high => &result.high,
                .keep => &result.z,
            };
            dest.* = try dest.add(coeff);
        }
    }
    for (out.data) |part| if (!part.valid(window.level)) return error.Inaccurate;
    return out;
}

test "trivalent signed count, deterministic XOR and free internal bit" {
    const a = std.testing.allocator;
    const p = Program{ .bits = 4, .pins = &.{ 0, 1 }, .gates = &.{ .binary(0, 1, 2, .xor), .sign(2) } };
    var y = try p.contract(a, false);
    defer y.deinit();
    try std.testing.expectEqualSlices(i128, &.{ 2, -2, -2, 2 }, y.data);
    var count = try p.contract(a, true);
    defer count.deinit();
    try std.testing.expectEqualSlices(i128, &.{ 2, 2, 2, 2 }, count.data);
}
test "SIMD lane displacement acts at one end only" {
    const a = std.testing.allocator;
    const p = Program{ .bits = 3, .pins = &.{ 0, 1 }, .gates = &.{ .equal(0, 2), .equal(2, 1) } };
    var replica = try p.replicate(a, 2, &.{ 0, 0, 1 });
    defer replica.deinit();
    var y = try replica.program.contract(a, false);
    defer y.deinit();
    try std.testing.expectEqual(4, y.supportSize());
    try std.testing.expectEqual(1, try y.get(&.{ 0, 1, 1, 0 }));
    try std.testing.expectEqual(0, try y.get(&.{ 0, 1, 0, 1 }));
    try std.testing.expectError(error.InvalidShift, p.replicate(a, 2, &.{ 1, 0, 0 }));
}
test "9.2 descriptor arithmetic and cutoffs" {
    const a = std.testing.allocator;
    const p = Program{ .bits = 2, .pins = &.{ 0, 1 }, .gates = &.{.equal(0, 1)} };
    const w = try Window.init(8, 4, 2, 0.5, 1, 3);
    try std.testing.expectEqual(-24, w.bottom);
    try std.testing.expectEqual(22, w.low_rate);
    try std.testing.expectEqual(116, w.high_rate);
    var y = try evaluate(a, &.{ .{ .program = p, .exponent = 8 }, .{ .program = p, .exponent = -25 }, .{ .program = p, .exponent = -24 } }, w);
    defer y.deinit();
    try std.testing.expect(y.data[0].low.eql(.pow2(-25)));
    try std.testing.expect(y.data[3].z.eql(.pow2(-24)));
    try std.testing.expect(y.data[0].high.eql(.pow2(8)));
}
