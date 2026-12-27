//! Ordered-pair packing, relocation of both copies and exact decoding.
//! The plan is built from lengths, before any message bits are known.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;

pub const Parameters = struct {
    factors: usize,
    quantum: usize,
    lambda: usize,
    per_factor: usize,

    pub fn size(p: Parameters) !usize {
        if (p.factors == 0 or p.quantum == 0 or p.lambda == 0 or p.per_factor == 0 or
            p.lambda % p.quantum != 0 or p.per_factor % p.quantum != 0) return error.InvalidDimension;
        const n = try math.mul(usize, p.factors, p.per_factor);
        if (n / 2 < p.lambda) return error.PinCapacity;
        return n;
    }
};

pub const Message = struct { from: usize, to: usize, bits: usize };
pub const Link = struct {
    message: Message,
    /// Offset in the unpadded string, in the order of the job list.
    input: usize,
    /// Offset in the active string w.
    start: usize,
};
pub const Pair = struct {
    start: usize = 0,
    raw: usize = 0,
    rounded: usize = 0,
};
pub const Load = struct {
    raw: usize = 0,
    padded: usize = 0,
};
pub const Piece = struct {
    link: usize,
    offset: usize,
    len: usize,
    /// Offsets at each factor after the routers have chosen an order.
    send: usize,
    receive: usize,
};
pub const Packing = struct {
    arena: std.heap.ArenaAllocator,
    spec: Parameters,
    links: []Link,
    pairs: []Pair,
    loads: []Load,
    /// One factor per global interval of Q positions. Both λ-bit copies
    /// begin at their fixed offsets, even when ℓ < λ.
    destination: []usize,
    raw: usize,
    active: usize,

    pub fn deinit(p: *Packing) void {
        p.arena.deinit();
        p.* = undefined;
    }

    pub fn init(a: A, s: Parameters, messages: []const Message) !Packing {
        const size = try s.size();
        const T = s.factors;
        const Q = s.quantum;
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        const m = arena.allocator();
        const links = try m.alloc(Link, messages.len);
        const pairs = try m.alloc(Pair, try math.mul(usize, T, T));
        const loads = try m.alloc(Load, T);
        @memset(pairs, .{});
        @memset(loads, .{});
        var raw: usize = 0;
        for (messages, links) |x, *l| {
            if (x.from >= T or x.to >= T) return error.InvalidIndex;
            const b = &pairs[x.from * T + x.to];
            l.* = .{ .message = x, .input = raw, .start = b.raw };
            raw = try math.add(usize, raw, x.bits);
            b.raw = try math.add(usize, b.raw, x.bits);
        }
        if (raw > s.lambda) return error.MessageCapacity;
        const dest = try m.alloc(usize, size / Q);
        @memset(dest, T);
        var active: usize = 0;
        for (pairs, 0..) |*b, k| {
            const i = k / T;
            const j = k % T;
            const units = try math.divCeil(usize, b.raw, Q);
            b.start = active;
            b.rounded = try math.mul(usize, Q, units);
            active = try math.add(usize, active, b.rounded);
            if (active > s.lambda) return error.MessageCapacity;
            for ([_]usize{ i, j }, 0..) |f, copy| {
                const v = &loads[f];
                v.raw = try math.add(usize, v.raw, b.raw);
                v.padded = try math.add(usize, v.padded, b.rounded);
                if (v.padded > s.per_factor) return error.PinCapacity;
                @memset(dest[(b.start + copy * s.lambda) / Q ..][0..units], f);
            }
        }
        for (links) |*l| l.start += pairs[l.message.from * T + l.message.to].start;
        const used = try m.alloc(usize, T);
        for (used, loads) |*v, x| v.* = x.padded / Q;
        const count = s.per_factor / Q;
        var factor: usize = 0;
        for (dest) |*d| if (d.* == T) {
            while (factor < T and used[factor] == count) factor += 1;
            if (factor == T) return error.PinCapacity;
            d.* = factor;
            used[factor] += 1;
        };
        for (used) |x| if (x != count) return error.PinCapacity;
        return .{ .arena = arena, .spec = s, .links = links, .pairs = pairs, .loads = loads, .destination = dest, .raw = raw, .active = active };
    }

    pub fn verify(p: Packing, a: A, s: Parameters, messages: []const Message) !void {
        var q = try init(a, s, messages);
        defer q.deinit();
        if (!std.meta.eql(p.spec, s) or p.raw != q.raw or p.active != q.active or
            !std.mem.eql(usize, p.destination, q.destination)) return error.InvalidPacking;
        inline for (.{ "links", "pairs", "loads" }) |name| {
            const l = @field(p, name);
            const r = @field(q, name);
            if (l.len != r.len) return error.InvalidPacking;
            for (l, r) |x, y| if (!std.meta.eql(x, y)) return error.InvalidPacking;
        }
    }

    /// Pack the original concatenation. Padding is forced in every
    /// ordered pair, including the diagonal pairs.
    pub fn encode(p: Packing, a: A, raw: []const u1) ![]u1 {
        if (raw.len != p.raw) return error.InvalidShape;
        const w = try a.alloc(u1, p.active);
        @memset(w, 0);
        for (p.links) |l| @memcpy(w[l.start..][0..l.message.bits], raw[l.input..][0..l.message.bits]);
        return w;
    }

    pub fn check(p: Packing, w: []const u1) !void {
        if (w.len != p.active) return error.InvalidShape;
        for (p.pairs) |b| if (std.mem.indexOfScalar(u1, w[b.start + b.raw .. b.start + b.rounded], 1) != null)
            return error.InvalidPadding;
    }

    pub fn decode(p: Packing, a: A, w: []const u1) ![]u1 {
        try p.check(w);
        const data = try a.alloc(u1, p.raw);
        for (p.links) |l| @memcpy(data[l.input..][0..l.message.bits], w[l.start..][0..l.message.bits]);
        return data;
    }

    pub fn pins(p: Packing, a: A, w: []const u1) ![]u1 {
        try p.check(w);
        const out = try a.alloc(u1, try p.spec.size());
        @memset(out, 0);
        @memcpy(out[0..w.len], w);
        @memcpy(out[p.spec.lambda..][0..w.len], w);
        return out;
    }

    pub fn read(p: Packing, a: A, values: []const u1) ![]u1 {
        const l = p.spec.lambda;
        if (values.len != try p.spec.size()) return error.InvalidShape;
        if (!std.mem.eql(u1, values[0..l], values[l .. 2 * l])) return error.DifferentCopies;
        if (std.mem.indexOfScalar(u1, values[p.active..l], 1) != null or std.mem.indexOfScalar(u1, values[2 * l ..], 1) != null)
            return error.InvalidPadding;
        return p.decode(a, values[0..p.active]);
    }

    /// Split at message and Q-interval boundaries. The router's
    /// inverse maps an original interval to a factor-major slot.
    pub fn pieces(p: Packing, a: A, inverse: []const usize) ![]Piece {
        const q = p.spec.quantum;
        const count = p.spec.per_factor / q;
        if (inverse.len != p.destination.len) return error.InvalidShape;
        const seen = try a.alloc(bool, inverse.len);
        defer a.free(seen);
        @memset(seen, false);
        for (inverse, p.destination) |i, f| {
            if (i >= seen.len or seen[i] or i / count != f) return error.InvalidAssignment;
            seen[i] = true;
        }
        var parts: std.ArrayList(Piece) = .empty;
        defer parts.deinit(a);
        for (p.links, 0..) |l, j| {
            var off: usize = 0;
            while (off < l.message.bits) {
                const x = l.start + off;
                const len = @min(q - x % q, l.message.bits - off);
                const send = inverse[x / q] % count * q + x % q;
                const receive = inverse[(x + p.spec.lambda) / q] % count * q + x % q;
                try parts.append(a, .{ .link = j, .offset = off, .len = len, .send = send, .receive = receive });
                off += len;
            }
        }
        if (parts.items.len > @as(u128, p.links.len) + p.active / q) return error.InvalidPacking;
        return parts.toOwnedSlice(a);
    }
};

test "ordered self-pair padding, two distinct λ-slots and port splitting" {
    const t = std.testing;
    const a = t.allocator;
    const messages = [_]Message{ .{ .from = 1, .to = 0, .bits = 1 }, .{ .from = 0, .to = 0, .bits = 3 }, .{ .from = 1, .to = 0, .bits = 5 } };
    const s = Parameters{ .factors = 2, .quantum = 4, .lambda = 16, .per_factor = 32 };
    var p = try Packing.init(a, s, &messages);
    defer p.deinit();
    try p.verify(a, s, &messages);
    try t.expectEqual(12, p.active);
    try t.expectEqual(16, p.loads[0].padded);
    try t.expectEqual(4, p.links[0].start);
    const data = [_]u1{ 1, 1, 1, 1, 0, 1, 1, 0, 1 };
    const w = try p.encode(a, &data);
    defer a.free(w);
    const values = try p.pins(a, w);
    defer a.free(values);
    const decoded = try p.read(a, values);
    defer a.free(decoded);
    try t.expectEqualSlices(u1, &data, decoded);
    const router = @import("feedback_router.zig");
    var h = try router.Hardware.init(a, .{ .factors = 2, .bundles = 4, .intervals = 2, .quantum = 4 }, .{});
    defer h.deinit();
    var path = try h.configure(a, p.destination);
    defer path.deinit();
    const routed = try path.routeRows(u1, a, values);
    defer a.free(routed);
    const ports = try p.pieces(a, path.inverse);
    defer a.free(ports);
    try t.expectEqual(4, ports.len);
    for (ports) |v| {
        const l = p.links[v.link];
        const want = data[l.input + v.offset ..][0..v.len];
        try t.expectEqualSlices(u1, want, routed[l.message.from * s.per_factor + v.send ..][0..v.len]);
        try t.expectEqualSlices(u1, want, routed[l.message.to * s.per_factor + v.receive ..][0..v.len]);
    }
    values[0] ^= 1;
    try t.expectError(error.DifferentCopies, p.read(a, values));
    w[3] = 1;
    try t.expectError(error.InvalidPadding, p.decode(a, w));
    p.links[1].start += 1;
    try t.expectError(error.InvalidPacking, p.verify(a, s, &messages));
}
