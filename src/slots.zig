//! The two packings of §10. A base arc and a lane identify an old
//! field. Tables below are indexed by the base graph only. All lane
//! permutations and both choices for D* are computed on demand.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const energy = @import("energy.zig");
const Layout = energy.Layout;

pub const Shape = struct {
    d: usize,
    colors: usize,
    tags: usize,
    K: usize,
    Q: usize,
    residual: usize,

    pub fn minimum(d: usize) !usize {
        if (d < 2 or !math.isPowerOfTwo(d)) return error.InvalidDegree;
        if (d >= @bitSizeOf(usize) / 2) return error.Overflow;
        const bits = 2 * d + 1;
        const k = try math.mul(usize, d, @as(usize, 1) << @intCast(bits));
        const forbidden = 2 * d * ((d + 1) + (d + 1) * (d + 1));
        const tags = try math.ceilPowerOfTwo(usize, forbidden + 1);
        return math.mul(usize, k, tags);
    }

    pub fn init(d: usize, length: usize) !Shape {
        const min = try minimum(d);
        if (length < min or !math.isPowerOfTwo(length)) return error.InsufficientLanes;
        const k = d * (@as(usize, 1) << @intCast(2 * d + 1));
        return .{ .d = d, .colors = 2 * d + 1, .tags = min / k, .K = k, .Q = k / 4 * 3, .residual = length / min };
    }
    pub fn lanes(s: Shape) usize {
        return s.K * s.tags * s.residual;
    }
    pub fn split(s: Shape, id: usize) !Lane {
        if (id >= s.lanes()) return error.InvalidLane;
        const u = id / s.residual;
        return .{ .g = id % s.residual, .h = u % s.d, .bits = (u % s.K) / s.d, .tag = u / s.K };
    }
    pub fn join(s: Shape, l: Lane) !usize {
        if (l.g >= s.residual or l.h >= s.d or l.bits >= s.K / s.d or l.tag >= s.tags) return error.InvalidLane;
        return (l.tag * s.K + l.bits * s.d + l.h) * s.residual + l.g;
    }
};

pub const Lane = struct { bits: usize, h: usize, tag: usize, g: usize };
pub const Vertex = struct { base: usize, lane: usize };
pub const Wire = struct { arc: usize, lane: usize };
pub const Bundle = struct { arc: usize, tag: usize, g: usize };
pub const Piece = struct {
    bundle: Bundle,
    kind: enum { ab, cd },
    index: usize,
    /// CD is traversed backwards iff only the destination is thin.
    reverse: bool = false,
};
pub const Roles = struct { a: Vertex, b: Vertex, d: Vertex };
pub const Choice = enum { first, second };

fn bit(i: usize) usize {
    return @as(usize, 1) << @intCast(i);
}
fn insert(x: usize, place: usize, val: bool) usize {
    const m = bit(place);
    return ((x & ~(m - 1)) << 1) | (x & (m - 1)) | (if (val) m else 0);
}
fn remove(x: usize, place: usize) usize {
    const m = bit(place);
    return ((x >> 1) & ~(m - 1)) | (x & (m - 1));
}
fn insertPair(x: usize, i: usize, v: bool, j: usize, w: bool) usize {
    if (i < j) return insert(insert(x, i, v), j, w);
    return insert(insert(x, j, w), i, v);
}
fn removePair(x: usize, i: usize, j: usize) usize {
    return remove(remove(x, @max(i, j)), @min(i, j));
}

pub const Arc = struct { from: usize, to: usize, shift: usize };
pub const Graph = struct { bases: usize, lanes: usize, arcs: []const Arc };

const Entry = struct { from: usize, to: usize, shift: usize, delta: Lane, out: usize, in: usize };
const Base = struct { color: usize, offset: usize };

pub const Plan = struct {
    allocator: A,
    shape: Shape,
    vertices: []const Base,
    arcs: []const Entry,
    outbound: []const usize,
    inbound: []const usize,

    pub fn deinit(p: *Plan) void {
        p.allocator.free(p.vertices);
        p.allocator.free(p.arcs);
        p.allocator.free(p.outbound);
        p.allocator.free(p.inbound);
        p.* = undefined;
    }

    pub fn init(a: A, data: Layout) !Plan {
        const arcs = try a.alloc(Arc, data.arcs.len);
        defer a.free(arcs);
        for (data.arcs, arcs) |e, *x| {
            if (e.widths.len != data.lanes) return error.InvalidShape;
            x.* = .{ .from = e.from, .to = e.to, .shift = e.shift };
        }
        return build(a, .{ .bases = data.bases, .lanes = data.lanes, .arcs = arcs });
    }
    /// Explicit incidence order gives the incoming and outgoing slot
    /// numbers. Parallel base arcs may have different translations.
    pub fn build(a: A, data: Graph) !Plan {
        const n = data.bases;
        const m = data.arcs.len;
        if (n < 2 or m % n != 0) return error.InvalidShape;
        const s = try Shape.init(m / n, data.lanes);
        _ = try math.mul(usize, n, s.tags);
        const vertices = try a.alloc(Base, n);
        errdefer a.free(vertices);
        const arcs = try a.alloc(Entry, m);
        errdefer a.free(arcs);
        const outbound = try a.alloc(usize, m);
        errdefer a.free(outbound);
        const inbound = try a.alloc(usize, m);
        errdefer a.free(inbound);
        const counts = try a.alloc([2]usize, n);
        defer a.free(counts);
        @memset(counts, .{ 0, 0 });
        for (data.arcs, arcs, 0..) |e, *r, id| {
            if (e.from >= n or e.to >= n or e.from == e.to or e.shift >= data.lanes) return error.InvalidArc;
            const o = counts[e.from][0];
            const i = counts[e.to][1];
            if (i >= s.d or o >= s.d) return error.InvalidDegree;
            r.* = .{ .from = e.from, .to = e.to, .shift = e.shift, .delta = try s.split(e.shift), .out = o, .in = i };
            outbound[e.from * s.d + o] = id;
            inbound[e.to * s.d + i] = id;
            counts[e.from][0] += 1;
            counts[e.to][1] += 1;
        }
        const p = Plan{ .allocator = a, .shape = s, .vertices = vertices, .arcs = arcs, .outbound = outbound, .inbound = inbound };
        const used = try a.alloc(bool, s.tags);
        defer a.free(used);
        for (vertices, 0..) |*v, x| {
            var marked: usize = 0;
            @memset(used, false);
            for (0..2 * s.d) |i| {
                const j = if (i < s.d) outbound[x * s.d + i] else inbound[x * s.d + i - s.d];
                const e = arcs[j];
                const y = if (i < s.d) e.to else e.from;
                if (y < x) marked |= bit(vertices[y].color);
                for (0..s.d + 1) |k| {
                    const tag = e.delta.tag ^ p.disp(x, k);
                    used[tag] = true;
                    if (y < x) {
                        for (0..s.d + 1) |l| used[tag ^ vertices[y].offset ^ p.disp(y, l)] = true;
                    }
                }
            }
            const color = @ctz(~marked);
            if (color >= s.colors) return error.BadColoring;
            v.* = .{ .color = color, .offset = std.mem.indexOfScalar(bool, used, false) orelse return error.NoOffset };
        }
        try p.verify();
        return p;
    }
    fn disp(p: Plan, x: usize, k: usize) usize {
        if (k == 0) return 0;
        return p.arcs[p.outbound[x * p.shape.d + k - 1]].delta.tag;
    }
    pub fn verify(p: Plan) !void {
        const s = p.shape;
        for (p.vertices) |v| if (v.color >= s.colors or v.offset >= s.tags) return error.InvalidLabel;
        for (p.arcs, 0..) |e, j| {
            if (p.vertices[e.from].color == p.vertices[e.to].color) return error.BadColoring;
            if (p.outbound[e.from * s.d + e.out] != j or p.inbound[e.to * s.d + e.in] != j) return error.InvalidIncidence;
            for ([_]usize{ e.from, e.to }) |x| for (0..s.d + 1) |k| {
                if (p.vertices[x].offset == e.delta.tag ^ p.disp(x, k)) return error.InvalidOffset;
            };
            for (0..s.d + 1) |k| for (0..s.d + 1) |l| {
                if (p.vertices[e.from].offset ^ p.vertices[e.to].offset == e.delta.tag ^ p.disp(e.from, k) ^ p.disp(e.to, l)) return error.InvalidOffset;
            };
        }
    }
    pub fn bases(p: Plan) usize {
        return p.vertices.len * p.shape.tags;
    }
    fn thick(p: Plan, x: usize, l: Lane) bool {
        return (l.bits & bit(p.vertices[x].color)) != 0;
    }
    fn checked(p: Plan, b: Bundle) !Entry {
        if (b.arc >= p.arcs.len or b.tag >= p.shape.tags or b.g >= p.shape.residual) return error.InvalidBundle;
        return p.arcs[b.arc];
    }
    fn assigned(p: Plan, x: usize, l: Lane) Bundle {
        return .{ .arc = p.outbound[x * p.shape.d + l.h], .tag = l.tag ^ p.vertices[x].offset, .g = l.g };
    }
    fn ends(p: Plan, b: Bundle, e: Entry) [2]Vertex {
        return .{ .{ .base = e.from * p.shape.tags + b.tag, .lane = b.g }, .{ .base = e.to * p.shape.tags + (b.tag ^ e.delta.tag), .lane = b.g ^ e.delta.g } };
    }
    /// Pack an old position consistently across all its occurrences.
    pub fn image(p: Plan, x: Vertex, choice: Choice) !Vertex {
        if (x.base >= p.vertices.len) return error.InvalidVertex;
        const l = try p.shape.split(x.lane);
        if (p.thick(x.base, l)) return .{ .base = x.base * p.shape.tags + l.tag, .lane = l.g };
        const b = p.assigned(x.base, l);
        return p.ends(b, p.arcs[b.arc])[@intFromBool(choice == .second)];
    }

    pub fn locate(p: Plan, w: Wire) !Piece {
        if (w.arc >= p.arcs.len) return error.InvalidArc;
        const s = p.shape;
        const e = p.arcs[w.arc];
        const u = try s.split(w.lane);
        const v = try s.split(w.lane ^ e.shift);
        const c = p.vertices[e.from].color;
        const d = p.vertices[e.to].color;
        if (!p.thick(e.from, u)) return .{ .bundle = p.assigned(e.from, u), .kind = .cd, .index = remove(u.bits, c) * s.d + e.out };
        if (!p.thick(e.to, v)) return .{ .bundle = p.assigned(e.to, v), .kind = .cd, .index = s.K / 2 + removePair(v.bits, c, d) * s.d + e.in, .reverse = true };
        return .{ .bundle = .{ .arc = w.arc, .tag = u.tag, .g = u.g }, .kind = .ab, .index = removePair(u.bits, c, d) * s.d + u.h };
    }
    pub fn wire(p: Plan, t: Piece) !Wire {
        const b = t.bundle;
        const bundle = try p.checked(b);
        const x = bundle.from;
        const color = p.vertices[x].color;
        const s = p.shape;
        const i = t.index;
        if (t.kind == .ab) {
            if (i >= s.K / 4 or t.reverse) return error.InvalidPiece;
            const next = p.vertices[bundle.to].color;
            const u = insertPair(i / s.d, color, true, next, bundle.delta.bits & bit(next) == 0);
            return .{ .arc = b.arc, .lane = try s.join(.{ .bits = u, .h = i % s.d, .tag = b.tag, .g = b.g }) };
        }
        const j = b.tag ^ p.vertices[x].offset;
        if (i >= s.Q or t.reverse != (i >= s.K / 2)) return error.InvalidPiece;
        if (!t.reverse) {
            const a = p.outbound[x * s.d + i % s.d];
            const u = insert(i / s.d, color, false);
            return .{ .arc = a, .lane = try s.join(.{ .bits = u, .h = bundle.out, .tag = j, .g = b.g }) };
        }
        const a = p.inbound[x * s.d + i % s.d];
        const e = p.arcs[a];
        const other = p.vertices[e.from].color;
        const u = insertPair((i - s.K / 2) / s.d, color, false, other, e.delta.bits & bit(other) == 0);
        const lane = try s.join(.{ .bits = u, .h = bundle.out, .tag = j, .g = b.g });
        return .{ .arc = a, .lane = lane ^ e.shift };
    }

    pub fn roles(p: Plan, b: Bundle, i: usize, choice: Choice) !Roles {
        const ab = p.ends(b, try p.checked(b));
        const rev = i >= p.shape.K / 2;
        const w = try p.wire(.{ .bundle = b, .kind = .cd, .index = i, .reverse = rev });
        const e = p.arcs[w.arc];
        const d = try p.image(if (rev) .{ .base = e.from, .lane = w.lane } else .{ .base = e.to, .lane = w.lane ^ e.shift }, choice);
        if (d.base == ab[0].base or d.base == ab[1].base or ab[0].base == ab[1].base) return error.Collision;
        return .{ .a = ab[0], .b = ab[1], .d = d };
    }
};

fn example(a: A, n: usize) !Plan {
    const m = try Shape.minimum(2);
    const arcs = [_]Arc{ .{ .from = 2, .to = 1, .shift = 15 }, .{ .from = 1, .to = 2, .shift = n * m - 1 }, .{ .from = 0, .to = 1, .shift = 721 }, .{ .from = 2, .to = 0, .shift = m - 7 }, .{ .from = 1, .to = 0, .shift = 0 }, .{ .from = 0, .to = 2, .shift = 421 } };
    return Plan.build(a, .{ .bases = 3, .lanes = m * n, .arcs = &arcs });
}
test "slot packing is a permutation, both placements have balanced A, B and D* multiplicities" {
    const a = std.testing.allocator;
    const t = std.testing;
    var p = try example(a, 2);
    defer p.deinit();
    const s = p.shape;
    try t.expectEqual(64, s.K);
    try t.expectEqual(48, s.Q);
    try t.expectEqual(64, s.tags);
    const counts = try a.alloc([2][3]usize, p.bases() * s.residual);
    defer a.free(counts);
    @memset(counts, .{ .{ 0, 0, 0 }, .{ 0, 0, 0 } });
    var kinds = [_]usize{ 0, 0, 0 };
    for (p.arcs, 0..) |e, id| for (0..s.lanes()) |i| {
        const w = Wire{ .arc = id, .lane = i };
        const piece = try p.locate(w);
        try t.expectEqual(w, try p.wire(piece));
        const u = Vertex{ .base = e.from, .lane = i };
        const v = Vertex{ .base = e.to, .lane = i ^ e.shift };
        kinds[if (piece.kind == .ab) @as(usize, 0) else if (piece.reverse) @as(usize, 2) else 1] += 1;
        for ([_]Choice{ .first, .second }, 0..) |choice, pick| {
            const src = try p.image(u, choice);
            const dst = try p.image(v, choice);
            if (piece.kind == .ab) {
                try t.expectEqual(p.ends(piece.bundle, e), [2]Vertex{ src, dst });
                continue;
            }
            const roles = try p.roles(piece.bundle, piece.index, choice);
            try t.expectEqual(if (choice == .first) roles.a else roles.b, if (piece.reverse) dst else src);
            try t.expectEqual(roles.d, if (piece.reverse) src else dst);
            for ([_]Vertex{ roles.a, roles.b, roles.d }, 0..) |role, k| counts[role.base * s.residual + role.lane][pick][k] += 1;
        }
    };
    const m = s.lanes() * p.arcs.len / 4;
    try t.expectEqual([3]usize{ m, m * 2, m }, kinds);
    for (counts) |at| for (at) |placement| for (placement) |cnt| try t.expectEqual(s.d * s.Q, cnt);
}

test "random access to a very large lane table and independent validation" {
    const a = std.testing.allocator;
    const t = std.testing;
    const d = 8;
    var arcs: [2 * d]Arc = undefined;
    const m = try Shape.minimum(d);
    for (&arcs, 0..) |*e, i| e.* = .{ .from = i % 2, .to = 1 - i % 2, .shift = (i * 317721) % m };
    var g = Graph{ .bases = 2, .lanes = m, .arcs = &arcs };
    var p = try Plan.build(a, g);
    defer p.deinit();
    for (0..127) |i| {
        const w = Wire{ .arc = i % arcs.len, .lane = @intCast(@as(u128, i) * 9798350176 % m) };
        try t.expectEqual(w, try p.wire(try p.locate(w)));
    }
    try t.expectError(error.InvalidLane, p.locate(.{ .arc = 0, .lane = m }));
    g.lanes /= 2;
    try t.expectError(error.InsufficientLanes, Plan.build(a, g));
    g.lanes = m;
    arcs[1].from = 0;
    arcs[1].to = 1;
    try t.expectError(error.InvalidDegree, Plan.build(a, g));
}
