//! Ordered contributor lists for §10.4. One row per output base
//! describes all lanes, including repeated uses of the same old input.
const std = @import("std");
const math = std.math;
const energy = @import("energy.zig");
const shrink = @import("shrink.zig");
const slots = @import("slots.zig");
const A = std.mem.Allocator;
const U = u256;

/// For output lane l, read old position origin XOR (l << shift).
pub const Slice = struct {
    origin: usize,
    shift: usize = 0,

    fn at(s: Slice, l: usize) usize {
        return s.origin ^ (l << @intCast(s.shift));
    }
};

pub const Shape = struct {
    input_bases: usize,
    input_lanes: usize,
    output_bases: usize,
    output_lanes: usize,
    arity: usize,

    pub fn valid(s: Shape) !void {
        if (s.arity == 0 or s.input_bases == 0 or s.output_bases == 0 or s.input_lanes == 0 or s.output_lanes == 0 or
            !math.isPowerOfTwo(s.input_lanes) or !math.isPowerOfTwo(s.output_lanes) or s.input_lanes < s.output_lanes) return error.InvalidShape;
        _ = try math.mul(usize, s.input_lanes, s.input_bases);
        _ = try math.mul(usize, s.output_lanes, s.output_bases);
        _ = try math.mul(usize, s.output_bases, s.arity);
    }
};

pub const Lists = struct {
    allocator: A,
    shape: Shape,
    rows: []Slice,

    fn alloc(a: A, s: Shape, limit: usize) !Lists {
        try s.valid();
        if (s.output_bases * s.arity > limit) return error.EntryLimit;
        return .{ .allocator = a, .shape = s, .rows = try a.alloc(Slice, s.output_bases * s.arity) };
    }
    pub fn deinit(p: *Lists) void {
        p.allocator.free(p.rows);
        p.* = undefined;
    }
    pub fn init(a: A, s: Shape, v: []const Slice) !Lists {
        var p = try alloc(a, s, v.len);
        errdefer p.deinit();
        if (p.rows.len != v.len) return error.InvalidLength;
        @memcpy(p.rows, v);
        try p.check();
        return p;
    }
    pub fn check(p: Lists) !void {
        const s = p.shape;
        try s.valid();
        if (p.rows.len != s.output_bases * s.arity) return error.InvalidLength;
        const max = math.log2_int(usize, s.input_lanes / s.output_lanes);
        for (p.rows) |r| if (r.origin >= s.input_lanes * s.input_bases or r.shift > max) return error.InvalidSlice;
    }
    pub fn source(p: Lists, j: usize, k: usize) !usize {
        const s = p.shape;
        try s.valid();
        if (j >= s.output_lanes * s.output_bases or k >= s.arity or p.rows.len != s.arity * s.output_bases) return error.InvalidIndex;
        const r = p.rows[j / s.output_lanes * s.arity + k];
        if (r.origin >= s.input_lanes * s.input_bases or r.shift > math.log2_int(usize, s.input_lanes / s.output_lanes)) return error.InvalidSlice;
        return r.at(j % s.output_lanes);
    }

    /// Compose translations with either high or low lane bits consumed.
    pub fn then(p: Lists, a: A, q: Lists, limit: usize) !Lists {
        try p.check();
        try q.check();
        const s = p.shape;
        const t = q.shape;
        if (s.output_bases != t.input_bases or s.output_lanes != t.input_lanes) return error.InvalidShape;
        var z = try alloc(a, .{ .input_bases = s.input_bases, .input_lanes = s.input_lanes, .output_bases = t.output_bases, .output_lanes = t.output_lanes, .arity = try math.mul(usize, t.arity, s.arity) }, limit);
        errdefer z.deinit();
        for (q.rows, 0..) |b, i| {
            const j = b.origin / s.output_lanes;
            const l = b.origin % s.output_lanes;
            for (p.rows[j * s.arity ..][0..s.arity], 0..) |r, k|
                z.rows[i * s.arity + k] = .{ .origin = r.at(l), .shift = b.shift + r.shift };
        }
        try z.check();
        return z;
    }
};

pub const Report = struct {
    /// A minimal integral a in y_j ≤ a (m + sum of contributors).
    multiple: usize,
    arity: usize,
    max_uses: usize,
    peak_factor: U,
    tail_factor: U,
    input_tail: U,
    output_tail: U,
    input_square: U,
    output_square: U,
    input_base_max: u128,
    output_base_max: u128,
};

fn square(x: usize) U {
    return @as(U, x) * x;
}
fn times(a: U, b: U) !U {
    return math.mul(U, a, b);
}

/// Check (10.4) without floating-point comparisons. The y entries
/// may be ordinary loads or individual weighted correction counts.
pub fn inspect(a: A, p: Lists, x: []const usize, y: []const usize, m: usize, threshold: usize) !Report {
    try p.check();
    const s = p.shape;
    if (x.len != s.input_lanes * s.input_bases or y.len != s.output_lanes * s.output_bases or threshold < m) return error.InvalidShape;
    const uses = try a.alloc(usize, x.len);
    defer a.free(uses);
    @memset(uses, 0);
    var mul: usize = 0;
    var c: usize = 0;
    for (y, 0..) |w, j| {
        var t: U = m;
        const i = j / s.output_lanes;
        for (p.rows[i * s.arity ..][0..s.arity]) |r| {
            const h = r.at(j % s.output_lanes);
            uses[h] = try math.add(usize, uses[h], 1);
            c = @max(c, uses[h]);
            t += x[h];
        }
        if (w > 0) {
            if (t == 0) return error.MissingSource;
            mul = @max(mul, @as(usize, @intCast((w + t - 1) / t)));
        }
    }
    const peak = (@as(U, s.arity) + 1) * mul;
    const cutoff = try times(peak, threshold);
    const tail = try times(try times(square(mul), s.arity), c);
    var result = Report{ .multiple = mul, .arity = s.arity, .max_uses = c, .peak_factor = peak, .tail_factor = tail, .input_tail = 0, .output_tail = 0, .input_square = 0, .output_square = 0, .input_base_max = 0, .output_base_max = 0 };
    var tx: usize = 0;
    var ty: usize = 0;
    var total: u128 = 0;
    for (x, 0..) |v, i| {
        if (v < m) return error.LoadTooSmall;
        tx = @max(tx, v);
        total += v;
        if (i % s.input_lanes + 1 == s.input_lanes) {
            result.input_base_max = @max(total, result.input_base_max);
            total = 0;
        }
        result.input_square += square(v);
        result.input_tail += square(v -| threshold);
    }
    for (y, 0..) |v, i| {
        ty = @max(ty, v);
        total += v;
        if (i % s.output_lanes + 1 == s.output_lanes) {
            result.output_base_max = @max(total, result.output_base_max);
            total = 0;
        }
        result.output_square += square(v);
        if (v > cutoff) result.output_tail += square(v - @as(usize, @intCast(cutoff)));
    }
    if (ty > try times(peak, tx) or @as(u768, result.output_square) > @as(u768, 4) * tail * result.input_square or
        @as(u768, result.output_tail) > @as(u768, tail) * result.input_tail or
        @as(u768, result.output_base_max) > @as(u768, mul) * (@as(u768, s.output_lanes) * m + @as(u768, s.arity) * result.input_base_max)) return error.InvalidBound;
    return result;
}

test "two slice orientations compose and preserve clipped load bounds" {
    const t = std.testing;
    const a = t.allocator;
    var p = try Lists.init(a, .{ .input_bases = 2, .input_lanes = 8, .output_bases = 2, .output_lanes = 4, .arity = 2 }, &.{ .{ .origin = 3 }, .{ .origin = 13, .shift = 1 }, .{ .origin = 1 }, .{ .origin = 9 } });
    defer p.deinit();
    var q = try Lists.init(a, .{ .input_bases = 2, .input_lanes = 4, .output_bases = 1, .output_lanes = 2, .arity = 3 }, &.{ .{ .origin = 5, .shift = 1 }, .{ .origin = 3 }, .{ .origin = 3 } });
    defer q.deinit();
    var z = try p.then(a, q, 10);
    defer z.deinit();
    for (0..2) |j| for (0..6) |k| {
        try t.expectEqual(try p.source(try q.source(j, k / 2), k % 2), try z.source(j, k));
    };
    try t.expectError(error.EntryLimit, p.then(a, q, 5));
    var old = [_]usize{2} ** 16;
    old[0] = 128;
    const audit = try inspect(a, z, &old, &.{ 120, 3 }, 2, 3);
    try t.expectEqual(1, audit.multiple);
    try t.expectEqual(7, audit.peak_factor);
    try t.expectEqual(99 * 99, audit.output_tail);
    try t.expectEqual(125 * 125, audit.input_tail);
    try t.expect(audit.max_uses >= 2);
    z.rows[1].shift = 3;
    try t.expectError(error.InvalidSlice, z.check());
}

pub const Trace = struct {
    links: Lists,
    values: []usize,

    pub fn deinit(t: *Trace) void {
        t.links.allocator.free(t.values);
        t.links.deinit();
        t.* = undefined;
    }

    pub fn audit(t: Trace, a: A, old: energy.Loads, threshold: usize) !Report {
        if (old.lanes != t.links.shape.input_lanes) return error.InvalidShape;
        return inspect(a, t.links, old.data, t.values, old.base_load, threshold);
    }
};

fn wireSlice(p: shrink.Input, t: slots.Piece) !Slice {
    const e = try p.packing.wire(t);
    if (e.arc >= p.layout.arcs.len or e.lane >= p.layout.lanes) return error.InvalidWire;
    return .{ .origin = p.layout.arcs[e.arc].from * p.layout.lanes + e.lane };
}

fn sourceList(p: shrink.Input, index: usize, g: usize, out: []Slice) !void {
    const s = p.packing.shape;
    if (index >= p.widths.len or index / s.Q % s.residual != 0 or g >= s.residual or out.len != s.K / 4 + 1) return error.InvalidIndex;
    const block = index / s.Q / s.residual;
    const bundle = slots.Bundle{ .arc = block / s.tags, .tag = block % s.tags, .g = g };
    for (0..s.K / 4) |i| out[i] = try wireSlice(p, .{ .bundle = bundle, .kind = .ab, .index = i });
    const j = index % s.Q;
    out[s.K / 4] = try wireSlice(p, .{ .bundle = bundle, .kind = .cd, .index = j, .reverse = j >= s.K / 2 });
}

/// One occurrence per output base and residual lane. Each weighted
/// correction count can depend on the whole AB bundle and its CD field.
pub fn corrections(a: A, p: shrink.Input, rows: []const shrink.Row, limit: usize) !Trace {
    const s = p.packing.shape;
    if (rows.len != p.widths.len or rows.len % s.residual != 0) return error.InvalidShape;
    const arity = s.K / 4 + 1;
    var links = try Lists.alloc(a, .{ .input_bases = p.layout.bases, .input_lanes = p.layout.lanes, .output_bases = rows.len / s.residual, .output_lanes = s.residual, .arity = arity }, limit);
    errdefer links.deinit();
    const y = try a.alloc(usize, rows.len);
    errdefer a.free(y);
    for (0..links.shape.output_bases) |j| {
        const off = (j / s.Q) * s.residual * s.Q + j % s.Q;
        try sourceList(p, off, 0, links.rows[j * arity ..][0..arity]);
        for (0..s.residual) |g| {
            const row = rows[off + g * s.Q];
            y[j * s.residual + g] = try math.add(usize, row.high, row.low);
        }
    }
    try links.check();
    return .{ .links = links, .values = y };
}

/// Compute post-shrink loads without expanding parallel arcs. Each run
/// contributes its entire unsplit width at the respective endpoints.
pub fn retained(a: A, p: shrink.Input, w: shrink.Wiring, m: usize, limit: usize) !Trace {
    try w.verify(a);
    const s = p.packing.shape;
    if (w.sites != p.packing.bases() or w.stride != s.Q or w.lanes != s.residual or w.rows.len != p.widths.len) return error.InvalidShape;
    const n = try math.mul(usize, w.sites, w.lanes);
    const sides = try math.mul(usize, w.rows.len, 8);
    if (sides % n != 0) return error.InvalidShape;
    const width = s.K / 4 + 1;
    const k = try math.mul(usize, sides / n, width);
    var links = try Lists.alloc(a, .{ .input_bases = p.layout.bases, .input_lanes = p.layout.lanes, .output_bases = w.sites, .output_lanes = w.lanes, .arity = k }, limit);
    errdefer links.deinit();
    const y = try a.alloc(usize, n);
    errdefer a.free(y);
    @memset(y, m);
    const used = try a.alloc(usize, w.sites);
    defer a.free(used);
    @memset(used, 0);
    for (w.runs) |r| {
        const off = r.occurrence orelse continue;
        for ([_]usize{ r.from, r.to }, [_]usize{ r.source_shift, r.source_shift ^ r.shift }) |base, phase| {
            if (used[base] + width > k or phase >= w.lanes) return error.InvalidRun;
            try sourceList(p, off, phase, links.rows[base * k + used[base] ..][0..width]);
            used[base] += width;
            for (0..w.lanes) |g| {
                const b = off + (phase ^ g) * s.Q;
                if (b >= w.rows.len) return error.InvalidRun;
                const z = &y[base * w.lanes + g];
                z.* = try math.add(usize, z.*, w.rows[b].supply[r.kind]);
            }
        }
    }
    for (used) |u| if (u != k) return error.InvalidRun;
    try links.check();
    return .{ .links = links, .values = y };
}

test "trace both endpoints and correction counts through the actual six-point packing" {
    const t = std.testing;
    const a = t.allocator;
    const n = 2 * try slots.Shape.minimum(2);
    const widths = try a.alloc(usize, n);
    defer a.free(widths);
    for (widths, 0..) |*v, i| v.* = i % 5;
    var arcs: [4]energy.Arc = undefined;
    for (&arcs, 0..) |*e, i| e.* = .{ .from = i % 2, .to = 1 - i % 2, .shift = i * 13, .widths = widths };
    const g = energy.Layout{ .arcs = &arcs, .bases = 2, .lanes = n };
    var old = try g.loads(a, 1);
    defer old.deinit();
    var p = try shrink.Input.init(a, g, 4 * n);
    defer p.deinit();
    const rows = try a.alloc(shrink.Row, p.widths.len);
    defer a.free(rows);
    for (rows, 0..) |*row, i| row.* = .{ .supply = .{ i % 3, 0, 0, 0, 1, 1, 1, 2 }, .high = i % 2 };
    var w = try shrink.compile(a, p, rows, .{ .m = 1, .j = try @import("algebra.zig").Rational.init(63, 32), .c = .int(100) });
    defer w.deinit();
    var f = try corrections(a, p, rows, 500000);
    defer f.deinit();
    const h = try f.audit(a, old, 5);
    try t.expectEqual(0, h.output_tail);
    try t.expect(h.max_uses > 1);
    try t.expectError(error.EntryLimit, retained(a, p, w, 1, 100));
    var z = try retained(a, p, w, 1, 2000000);
    defer z.deinit();
    const r = try z.audit(a, old, 5);
    try t.expect(r.max_uses > h.max_uses);
    var sum: u128 = 0;
    for (z.values) |v| sum += v - 1;
    var expected: u128 = 0;
    for (rows) |row| expected += 2 * row.supply[0];
    try t.expectEqual(expected, sum);
    for (0..f.links.shape.output_bases) |j| {
        const s = p.packing.shape;
        const off = (j / s.Q) * s.residual * s.Q + j % s.Q;
        var list: [17]Slice = undefined;
        try sourceList(p, off, 1, &list);
        for (list, 0..) |t0, i| try t.expectEqual(t0.origin, try f.links.source(j * 2 + 1, i));
    }
}

/// Low-bit port splitting at restoration. Each end is charged at its
/// own old base. Arbitrary local detours are included in the new loads.
pub fn restored(a: A, old: energy.Layout, plan: @import("restore.zig").Plan, m: usize, limit: usize) !Trace {
    try plan.verify(a, old);
    const d = try old.degree();
    const g = plan.layout;
    var links = try Lists.alloc(a, .{ .input_bases = old.bases, .input_lanes = old.lanes, .output_bases = g.bases, .output_lanes = g.lanes, .arity = d }, limit);
    errdefer links.deinit();
    for (0..g.bases) |v| for (0..d) |i| {
        links.rows[v * d + i] = .{ .origin = (v / d) * old.lanes + i, .shift = math.log2_int(usize, d) };
    };
    try links.check();
    const load = try g.loads(a, m);
    return .{ .links = links, .values = load.data };
}

test "restoration charges both ends at their own old bases" {
    const t = std.testing;
    const a = t.allocator;
    const n = 32;
    var wires: [32]energy.Arc = undefined;
    var widths: [32][n]usize = undefined;
    for (&wires, &widths, 0..) |*e, *row, i| {
        for (row, 0..) |*v, j| v.* = (j + i) % 13;
        e.* = .{ .from = i % 2, .to = 1 - i % 2, .shift = (i * 9 + 10) % n, .widths = row };
    }
    const old = energy.Layout{ .bases = 2, .arcs = &wires, .lanes = n };
    var l = try old.loads(a, 3);
    defer l.deinit();
    var plan = try @import("restore.zig").compile(a, old, .{});
    defer plan.deinit();
    var z = try restored(a, old, plan, 3, 512);
    defer z.deinit();
    const r = try z.audit(a, l, 86);
    try t.expectEqual(16, r.max_uses);
    try t.expect(r.multiple <= 2);
    for (0..64) |j| for (0..16) |k| {
        try t.expectEqual(j / 32 * 32 + j % 2 * 16 + k, try z.links.source(j, k));
    };
}
