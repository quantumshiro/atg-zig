//! Trivalent binary logic with exact tagged permutations. The shape
//! of a gate or call is independent of its example bit assignment.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const rtl = @import("routing.zig");
const stage = @import("stage.zig");
const Gate = @import("program.zig").Gate;

pub const Budget = struct {
    wires: usize,
    gates: usize,
    incidences: usize,
};

pub const Net = struct {
    arena: std.heap.ArenaAllocator,
    block: stage.Block,
    path: []u1,
    incidences: usize,

    pub fn deinit(n: *Net) void {
        n.arena.deinit();
        n.* = undefined;
    }
    /// Validate physical arities including all external and tagged ports.
    /// Every internal variable must occur at least once.
    pub fn validate(n: Net, a: A) !void {
        const h = n.block.hardware;
        try h.validate(a);
        if (n.path.len != h.bits or n.block.settings.len != 0) return error.InvalidShape;
        const degree = try a.alloc(u8, h.bits);
        defer a.free(degree);
        @memset(degree, 0);
        for (h.pins) |v| degree[v] += 1;
        for (h.gates) |g| for (g.ids[0..g.arity]) |i| {
            degree[i] += 1;
        };
        var total: usize = 0;
        for (n.block.calls) |c| {
            if (c.enable != null or c.input.len != try c.tag.volume() or c.output.len != c.input.len or
                c.addresses.len != try math.mul(usize, try c.tag.len(), c.tag.height)) return error.InvalidShape;
            for ([_][]const usize{ c.input, c.output, c.addresses }) |list| {
                total = try math.add(usize, total, list.len);
                for (list) |v| {
                    if (v >= h.bits) return error.InvalidIndex;
                    if (degree[v] >= 2) return error.TooManyIncidences;
                    degree[v] += 1;
                }
            }
        }
        if (total != n.incidences) return error.InvalidAccounting;
        if (std.mem.indexOfScalar(u8, degree, 0) != null) return error.FreeVariable;
    }

    /// Score a supplied assignment in linear time without contracting
    /// the tensor over all assignments. The pin order belongs to block.
    pub fn weight(n: Net, a: A, assignment: []const u1) !i8 {
        try n.validate(a);
        if (assignment.len != n.path.len) return error.InvalidShape;
        var value: i8 = 1;
        for (n.block.hardware.gates) |g| {
            var ix: usize = 0;
            for (g.ids[0..g.arity]) |id| ix = ix * 2 + assignment[id];
            value *= g.data[ix];
            if (value == 0) return 0;
        }
        for (n.block.calls) |c| {
            const x = try extract(a, c.input, assignment);
            defer a.free(x);
            const y = try extract(a, c.output, assignment);
            defer a.free(y);
            const k = try extract(a, c.addresses, assignment);
            defer a.free(k);
            if (!try c.tag.acceptsBits(a, x, y, k, true)) return 0;
        }
        return value;
    }
    pub fn pins(n: Net, a: A) ![]u1 {
        try n.validate(a);
        return extract(a, n.block.hardware.pins, n.path);
    }
};

fn extract(a: A, ids: []const usize, path: []const u1) ![]u1 {
    const out = try a.alloc(u1, ids.len);
    for (ids, out) |i, *dst| dst.* = path[i];
    return out;
}

/// All temporary allocations and published slices belong to the
/// caller's arena. Each reuse of a wire consumes one copy tensor.
/// No copied tail carries an independent choice.
pub const Builder = struct {
    a: A,
    cap: Budget,
    values: std.ArrayList(u1) = .empty,
    tails: std.ArrayList(usize) = .empty,
    pins: std.ArrayList(usize) = .empty,
    gates: std.ArrayList(Gate) = .empty,
    calls: std.ArrayList(stage.Call) = .empty,
    cost: usize = 0,

    pub fn close(b: *Builder, owner: std.heap.ArenaAllocator) Net {
        return .{ .arena = owner, .block = .{ .hardware = .{ .bits = b.values.items.len, .pins = b.pins.items, .gates = b.gates.items }, .calls = b.calls.items }, .path = b.values.items, .incidences = b.cost };
    }
    pub fn value(b: *const Builder, id: usize) u1 {
        return b.values.items[id];
    }
    pub fn fresh(b: *Builder, v: u1) !usize {
        const id = b.values.items.len;
        if (id >= b.cap.wires) return error.WireLimit;
        try b.values.append(b.a, v);
        try b.tails.append(b.a, id);
        return id;
    }
    fn gate(b: *Builder, g: Gate) !void {
        if (b.gates.items.len >= b.cap.gates) return error.GateLimit;
        try b.gates.append(b.a, g);
    }
    pub fn open(b: *Builder, v: u1) !usize {
        const id = try b.fresh(v);
        try b.pins.append(b.a, id);
        return id;
    }
    pub fn constant(b: *Builder, v: u1) !usize {
        const id = try b.fresh(v);
        try b.gate(.pin(id, v));
        return id;
    }
    fn take(b: *Builder, i: usize) !usize {
        const j = b.tails.items[i];
        const x = try b.fresh(b.value(j));
        const y = try b.fresh(b.value(j));
        try b.gate(.copy(j, x, y));
        b.tails.items[i] = y;
        return x;
    }
    pub fn expose(b: *Builder, i: usize) !void {
        const v = try b.take(i);
        try b.pins.append(b.a, v);
    }
    pub fn fix(b: *Builder, i: usize, v: u1) !void {
        try b.gate(.pin(try b.take(i), v));
    }
    pub fn equal(b: *Builder, i: usize, j: usize) !void {
        const u = try b.take(i);
        try b.gate(.equal(u, try b.take(j)));
    }
    pub fn sign(b: *Builder, i: usize) !void {
        try b.gate(.sign(try b.take(i)));
    }
    pub fn logic(b: *Builder, i: usize, j: usize, comptime op: anytype) !usize {
        const u = try b.take(i);
        const v = try b.take(j);
        const x = b.value(i);
        const y = b.value(j);
        const result = try b.fresh(switch (op) {
            .xor => x ^ y,
            .@"and" => x & y,
            .@"or" => x | y,
            else => @compileError("unknown operation"),
        });
        try b.gate(.binary(u, v, result, op));
        return result;
    }

    pub fn select(b: *Builder, flag: usize, yes: usize, no: usize) !usize {
        const diff = try b.logic(yes, no, .xor);
        const change = try b.logic(flag, diff, .@"and");
        return b.logic(no, change, .xor);
    }
    pub fn lt(b: *Builder, x: []const usize, y: []const usize, zero: usize) !usize {
        if (x.len != y.len) return error.InvalidShape;
        var r = zero;
        var i = x.len;
        while (i != 0) {
            i -= 1;
            const diff = try b.logic(x[i], y[i], .xor);
            r = try b.select(diff, y[i], r);
        }
        return r;
    }

    /// The source addresses may be shared by several calls. Data and
    /// address positions both count as incidences with physical copies.
    pub fn tag(b: *Builder, t: rtl.Tag, src: []const usize, addr: []const usize) ![]const usize {
        const n = try t.len();
        const vol = try t.volume();
        if (src.len != vol or addr.len != try math.mul(usize, n, t.height)) return error.InvalidShape;
        for ([_]usize{ src.len, vol, addr.len }) |width| {
            if (width > b.cap.incidences - b.cost) return error.CircuitLimit;
            b.cost += width;
        }
        const x = try b.a.alloc(usize, vol);
        const y = try b.a.alloc(usize, vol);
        const q = try b.a.alloc(usize, addr.len);
        for (x, src) |*v, w| v.* = try b.take(w);
        for (q, addr) |*v, w| v.* = try b.take(w);
        for (0..n) |i| {
            var j: usize = 0;
            for (q[i * t.height ..][0..t.height]) |id| j = 2 * j + b.value(id);
            for (y[i * t.width ..][0..t.width], x[j * t.width ..][0..t.width]) |*v, w| v.* = try b.fresh(b.value(w));
        }
        try b.calls.append(b.a, .{ .tag = t, .input = x, .output = y, .addresses = q });
        return y;
    }
};
