//! Repacking step of §10. One physical base per group suffix. The
//! other high coordinates and the low coset remain as lanes. Paths
//! concatenate old fields at the source and split them at the far end.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const energy = @import("energy.zig");
const Layout = energy.Layout;
const lanes = @import("lanes.zig");
const t = std.testing;
pub const Segment = @import("restore.zig").Segment;

pub const Options = struct {
    /// Defaults to the old degree with a minimum of four for the trees.
    degree: usize = 0,
    /// Pad each cut argument with forced zeros. Null keeps its width.
    cut_padding: ?usize = null,
    max_fields: usize = math.maxInt(usize),
    max_segments: usize = math.maxInt(usize),
};

pub const Place = struct { base: usize, lane: usize };
pub const Cut = struct {
    field: usize,
    from: Place,
    to: Place,
    width: usize,
    padded: usize,
};

pub const Path = struct {
    /// With no segments, offset indexes the shared cut arguments.
    offset: usize,
    len: usize,
};

fn plus(x: usize, y: usize) !usize {
    return math.add(usize, x, y);
}
fn times(x: usize, y: usize) !usize {
    return math.mul(usize, x, y);
}

const Addresses = struct {
    p: lanes.Plan,
    r: usize,
    low: usize,
    starts: []const usize,
    roots: usize,

    fn init(a: A, p: lanes.Plan, r: usize) !Addresses {
        const list = try a.alloc(usize, p.group_sizes.len);
        var n: usize = 0;
        for (list, p.group_sizes) |*off, size| {
            off.* = n;
            n = try plus(n, r / size);
        }
        return .{ .p = p, .r = r, .low = p.transform.low, .starts = list, .roots = n };
    }
    fn root(g: Addresses, v: usize, i: usize) usize {
        return g.starts[v] + i / g.p.group_sizes[v];
    }
    fn residual(g: Addresses, j: usize) usize {
        return j / g.low / g.r * g.low + j % g.low;
    }
    fn locate(g: Addresses, v: usize, j: usize) Place {
        return .{ .base = g.root(v, j / g.low % g.r), .lane = g.residual(j) };
    }
};

const Bundle = struct {
    src: usize,
    dst: usize,
    shift: usize,
    bridge: usize = 0,
};

const Node = struct {
    owner: usize,
    parent: ?usize = null,
    used: usize = 0,
};

const Link = struct {
    from: usize,
    to: usize,
    shift: usize,
    widths: []usize,
};

const Build = struct {
    a: A,
    count: usize,
    options: Options,
    nodes: std.ArrayList(Node) = .empty,
    links: std.ArrayList(Link) = .empty,
    bundles: std.ArrayList(Bundle) = .empty,
    segments: std.ArrayList(Segment) = .empty,
    cuts: std.ArrayList(Cut) = .empty,

    fn node(g: *Build, owner: usize) !usize {
        const i = g.nodes.items.len;
        try g.nodes.append(g.a, .{ .owner = owner });
        return i;
    }

    fn link(g: *Build, from: usize, to: usize, shift: usize) !usize {
        if (from == to or shift >= g.count) return error.InvalidArc;
        const idx = g.links.items.len;
        if (idx >= g.options.max_fields / g.count) return error.FieldLimit;
        g.nodes.items[from].used += 1;
        g.nodes.items[to].used += 1;
        const w = try g.a.alloc(usize, g.count);
        @memset(w, 0);
        try g.links.append(g.a, .{ .from = from, .to = to, .shift = shift, .widths = w });
        return idx;
    }

    // Return the unique trunk for all the children on this side.
    fn tree(g: *Build, root: usize, u: usize, ids: []const usize, out: bool) !void {
        if (ids.len == 0) return;
        if (ids.len == 1) {
            const b = &g.bundles.items[ids[0]];
            if (out) b.src = u else b.dst = u;
            return;
        }
        const v = try g.node(root);
        const parent = if (out) try g.link(u, v, 0) else try g.link(v, u, 0);
        g.nodes.items[v].parent = parent;
        try g.tree(root, v, ids[0 .. ids.len / 2], out);
        try g.tree(root, v, ids[ids.len / 2 ..], out);
    }

    fn trees(g: *Build, roots: usize, out: bool) !void {
        const counts = try g.a.alloc(usize, roots + 1);
        @memset(counts, 0);
        const ids = try g.a.alloc(usize, g.bundles.items.len);
        for (g.bundles.items) |b| counts[if (out) b.src else b.dst] += 1;
        var n: usize = 0;
        for (counts) |*v| {
            n += v.*;
            v.* = n;
        }
        var i = g.bundles.items.len;
        while (i > 0) {
            i -= 1;
            const b = g.bundles.items[i];
            const u = if (out) b.src else b.dst;
            counts[u] -= 1;
            ids[counts[u]] = i;
        }
        for (0..roots) |u| try g.tree(u, u, ids[counts[u]..counts[u + 1]], out);
    }

    fn append(g: *Build, arc: usize, lane: usize, w: usize) !void {
        if (g.segments.items.len >= g.options.max_segments) return error.SegmentLimit;
        const cursor = &g.links.items[arc].widths[lane];
        try g.segments.append(g.a, .{ .arc = arc, .lane = lane, .offset = cursor.* });
        cursor.* = try plus(cursor.*, w);
    }

    fn route(g: *Build, b: Bundle, l: usize, w: usize) !Path {
        const start = g.segments.items.len;
        var v = b.src;
        while (g.nodes.items[v].parent) |i| {
            try g.append(i, l, w);
            v = g.links.items[i].from;
        }
        std.mem.reverse(Segment, g.segments.items[start..]);
        try g.append(b.bridge, l, w);
        v = b.dst;
        while (g.nodes.items[v].parent) |i| {
            try g.append(i, l ^ b.shift, w);
            v = g.links.items[i].to;
        }
        return .{ .offset = start, .len = g.segments.items.len - start };
    }

    fn pad(g: *Build, d: usize) !Layout {
        const n = g.nodes.items.len;
        var bases: usize = n;
        for (g.nodes.items) |v| {
            if (v.used > d) return error.InvalidDegree;
            if (v.used < d) bases = try plus(bases, 2);
        }
        const count = try times(bases, d);
        if (count > g.options.max_fields / g.count) return error.FieldLimit;
        const arcs = try g.a.alloc(energy.Arc, count);
        const zero = try g.a.alloc(usize, g.count);
        @memset(zero, 0);
        const Pad = struct {
            arcs: []energy.Arc,
            zero: []const usize,
            cursor: usize,
            fn write(p: *@This(), u: usize, v: usize) !void {
                if (p.cursor >= p.arcs.len) return error.InvalidPadding;
                p.arcs[p.cursor] = .{ .from = u, .to = v, .shift = 0, .widths = p.zero };
                p.cursor += 1;
            }
        };
        var z = Pad{ .arcs = arcs, .zero = zero, .cursor = g.links.items.len };
        for (g.links.items, 0..) |edge, i| {
            arcs[i] = .{ .from = edge.from, .to = edge.to, .shift = edge.shift, .widths = edge.widths };
            try z.write(edge.to, edge.from);
        }
        for (0..n) |i| {
            const k = d - g.nodes.items[i].used;
            if (k == 0) continue;
            const owner = g.nodes.items[i].owner;
            const u = try g.node(owner);
            const v = try g.node(owner);
            for (0..k) |_| {
                try z.write(i, u);
                try z.write(u, v);
                try z.write(v, i);
            }
            for (k..d) |_| {
                try z.write(u, v);
                try z.write(v, u);
            }
        }
        if (z.cursor != count or g.nodes.items.len != bases) return error.InvalidPadding;
        return .{ .bases = bases, .lanes = g.count, .arcs = arcs };
    }
};

pub const Plan = struct {
    arena: std.heap.ArenaAllocator,
    layout: Layout,
    roots: usize,
    /// The original group table responsible for each new base.
    owner: []const usize,
    /// Indexed by original arc number times old lane count plus old lane.
    fields: []const Path,
    segments: []const Segment,
    cuts: []const Cut,

    pub fn deinit(p: *Plan) void {
        p.arena.deinit();
        p.* = undefined;
    }

    pub fn path(p: Plan, i: usize) ![]const Segment {
        if (i >= p.fields.len) return error.InvalidIndex;
        const f = p.fields[i];
        if (f.len == 0) return &.{};
        const end = try plus(f.offset, f.len);
        if (end > p.segments.len) return error.InvalidPath;
        return p.segments[f.offset..end];
    }

    pub fn cut(p: Plan, i: usize) !?Cut {
        if (i >= p.fields.len) return error.InvalidIndex;
        const f = p.fields[i];
        if (f.len != 0) return null;
        if (f.offset >= p.cuts.len or p.cuts[f.offset].field != i) return error.InvalidCut;
        return p.cuts[f.offset];
    }
};

pub fn compile(a: A, old: Layout, m: usize, p: lanes.Parameters, choice: lanes.Plan, options: Options) !Plan {
    _ = try lanes.audit(a, old, m, p, choice);
    const degree = if (options.degree == 0) @max(@as(usize, 4), try old.degree()) else options.degree;
    if (degree < 4 or !math.isPowerOfTwo(degree)) return error.InvalidDegree;
    const fields = try times(old.arcs.len, old.lanes);
    if (fields > options.max_fields) return error.FieldLimit;
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    const temp = arena.allocator();
    const addr = try Addresses.init(temp, choice, p.r);
    const r = p.r;
    const tr = choice.transform;
    var g = Build{ .a = temp, .count = old.lanes / r, .options = options };
    for (0..addr.roots) |i| _ = try g.node(i);
    const starts = try temp.alloc(usize, old.arcs.len);
    const shifts = try temp.alloc(usize, old.arcs.len);
    for (old.arcs, starts, shifts) |e, *start, *shift| {
        shift.* = try tr.displacement(e.shift);
        start.* = g.bundles.items.len;
        if (choice.exceptional[e.from] or choice.exceptional[e.to]) continue;
        const stride = @min(choice.group_sizes[e.from], choice.group_sizes[e.to]);
        const delta = shift.* / addr.low % r;
        for (0..r / stride) |k| {
            const i = k * stride;
            try g.bundles.append(temp, .{ .src = addr.root(e.from, i), .dst = addr.root(e.to, i ^ delta), .shift = addr.residual(shift.*) });
        }
    }
    try g.trees(addr.roots, true);
    try g.trees(addr.roots, false);
    for (g.bundles.items) |*b| b.bridge = try g.link(b.src, b.dst, b.shift);
    const paths = try temp.alloc(Path, fields);
    for (old.arcs, 0..) |e, i| {
        const stride = @min(choice.group_sizes[e.from], choice.group_sizes[e.to]);
        for (0..old.lanes) |j| {
            const original = try tr.old(j);
            const w = e.widths[original];
            const id = i * old.lanes + original;
            if (choice.exceptional[e.from] or choice.exceptional[e.to]) {
                const pad = options.cut_padding orelse w;
                if (pad < w) return error.PaddingTooShort;
                paths[id] = .{ .offset = g.cuts.items.len, .len = 0 };
                try g.cuts.append(temp, .{ .field = id, .from = addr.locate(e.from, j), .to = addr.locate(e.to, j ^ shifts[i]), .width = w, .padded = pad });
            } else {
                const b = g.bundles.items[starts[i] + (j / addr.low % r) / stride];
                paths[id] = try g.route(b, addr.residual(j), w);
            }
        }
    }
    const layout = try g.pad(degree);
    const owners = try temp.alloc(usize, layout.bases);
    for (owners, g.nodes.items) |*dst, item| dst.* = item.owner;
    return .{ .arena = arena, .layout = layout, .roots = addr.roots, .owner = owners, .fields = paths, .segments = g.segments.items, .cuts = g.cuts.items };
}

pub const Audit = struct {
    original: usize,
    grouped: usize,
    positions: usize,
    input_peak: usize,
    peak: usize,
    maximum_base_sum: u128,
    squares: u256,
    scaled_tail: u512,
    cut_width: u128,
    padded_width: u128,
    bits: u128,
    active_bits: u128,
    /// Number of bases per group allowed by the tree construction.
    multiplicity: u256,
};

/// Reconstruct every path from the original field labels. The traversal
/// order is prescribed, so contiguous offsets check both coverage and
/// non-overlap, even when neighboring fields have different lengths.
pub fn verify(a: A, plan: Plan, old: Layout, m: usize, p: lanes.Parameters, choice: lanes.Plan, options: Options) !Audit {
    const before = try lanes.audit(a, old, m, p, choice);
    const d = try old.degree();
    const out = plan.layout;
    const degree = try out.degree();
    if (degree < 4 or degree != (if (options.degree == 0) @max(@as(usize, 4), d) else options.degree)) return error.InvalidDegree;
    const cells = try times(out.arcs.len, out.lanes);
    const num = try times(old.arcs.len, old.lanes);
    if (cells > options.max_fields or num > options.max_fields) return error.FieldLimit;
    if (plan.segments.len > options.max_segments) return error.SegmentLimit;
    if (out.lanes != old.lanes / p.r or plan.fields.len != num or plan.owner.len != out.bases) return error.InvalidShape;
    var tmp = std.heap.ArenaAllocator.init(a);
    defer tmp.deinit();
    const temp = tmp.allocator();
    const addr = try Addresses.init(temp, choice, p.r);
    if (plan.roots != addr.roots or out.bases < plan.roots) return error.InvalidShape;
    const new = try out.loads(temp, m);
    const orig = try old.loads(temp, m);
    const mult = 3 * (1 + 8 * @as(u256, d) * d);
    const counts = try temp.alloc(usize, plan.roots);
    @memset(counts, 0);
    for (plan.owner, 0..) |v, i| {
        if (v >= plan.roots or (i < plan.roots and i != v)) return error.InvalidOwner;
        counts[v] += 1;
        if (counts[v] > mult) return error.TooManyNodes;
    }
    const filled = try temp.alloc(usize, cells);
    @memset(filled, 0);
    var ncut: usize = 0;
    var segment: usize = 0;
    var cut_width: u128 = 0;
    var padded: u128 = 0;
    for (old.arcs, 0..) |e, i| {
        const is_cut = choice.exceptional[e.from] or choice.exceptional[e.to];
        for (0..old.lanes) |j| {
            const l = try choice.transform.old(j);
            const id = i * old.lanes + l;
            const w = e.widths[l];
            const src = addr.locate(e.from, j);
            const dst = addr.locate(e.to, try choice.transform.new(l ^ e.shift));
            if (is_cut) {
                const c = try plan.cut(id) orelse return error.InvalidCut;
                if (plan.fields[id].offset != ncut or c.width != w or c.padded < w or c.padded != (options.cut_padding orelse w) or !std.meta.eql(c.from, src) or !std.meta.eql(c.to, dst)) return error.InvalidCut;
                cut_width += w;
                padded += c.padded;
                ncut += 1;
                continue;
            }
            if (plan.fields[id].offset != segment or plan.fields[id].len == 0) return error.InvalidPath;
            var here = src;
            for (try plan.path(id)) |s| {
                if (s.arc >= out.arcs.len or here.lane != s.lane) return error.InvalidPath;
                const edge = out.arcs[s.arc];
                if (edge.from != here.base) return error.InvalidPath;
                const cursor = &filled[s.arc * out.lanes + s.lane];
                if (cursor.* != s.offset) return error.InvalidOffset;
                cursor.* = try plus(s.offset, w);
                const home = plan.owner[edge.from];
                const next = plan.owner[edge.to];
                if (home == next) {
                    if (edge.shift != 0 or (home != src.base and home != dst.base)) return error.InvalidOwner;
                } else if (home != src.base or next != dst.base) return error.InvalidOwner;
                here = .{ .base = edge.to, .lane = s.lane ^ edge.shift };
                segment += 1;
            }
            if (!std.meta.eql(here, dst)) return error.InvalidEndpoint;
        }
    }
    if (ncut != plan.cuts.len or segment != plan.segments.len) return error.InvalidShape;
    for (out.arcs, 0..) |e, i| if (!std.mem.eql(usize, e.widths, filled[i * out.lanes ..][0..out.lanes])) return error.Uncovered;

    const group_load = try temp.alloc(u128, before.groups);
    @memset(group_load, 0);
    var input_peak: usize = 0;
    for (0..old.bases) |v| for (orig.at(v), 0..) |w, l| {
        input_peak = @max(input_peak, w);
        const dest = addr.locate(v, try choice.transform.new(l));
        group_load[dest.base * out.lanes + dest.lane] += w;
    };
    const n: u512 = before.positions;
    const rx: u512 = @as(u512, p.r) * p.reference;
    const threshold = 2 * rx;
    var peak: usize = 0;
    var base_max: u128 = 0;
    var squares: u256 = 0;
    var tail: u512 = 0;
    for (plan.owner, 0..) |root, v| {
        var base_sum: u128 = 0;
        for (new.at(v), 0..) |w, l| {
            if (@as(u256, w) > 2 * @as(u256, group_load[root * out.lanes + l])) return error.LocalLoad;
            peak = @max(peak, w);
            squares += @as(u256, w) * w;
            base_sum += w;
            const excess = n * w -| threshold;
            tail += excess * excess;
        }
        base_max = @max(base_max, base_sum);
    }
    const z: u1024 = mult;
    const r: u1024 = p.r;
    const positions: u1024 = new.data.len;
    if (positions * r < n or positions * r > 6 * z * n) return error.GroupCount;
    if (@as(u512, peak) > 2 * @as(u512, p.r) * input_peak) return error.Peak;
    if (base_max * n > 4 * rx * out.lanes) return error.Mean;
    if (tail > 4 * @as(u1024, p.centeredFactor()) * z * before.squares * n * n) return error.Excess;
    if (@as(u1024, squares) * n * n > positions * (8 + 64 * z) * rx * rx) return error.SecondMoment;
    if (@as(u1024, new.y_squared) > degree * positions * squares) return error.WidthEnergy;
    if (@as(u1024, ncut) * p.high > 2 * @as(u1024, p.exceptionFactor()) * d * p.d * p.d * r * r * n) return error.CutCount;
    return .{ .original = before.positions, .grouped = before.groups, .positions = new.data.len, .multiplicity = mult, .input_peak = input_peak, .peak = peak, .maximum_base_sum = base_max, .squares = squares, .scaled_tail = tail, .cut_width = cut_width, .padded_width = padded, .bits = orig.width, .active_bits = new.width };
}

test "a whole binary tree per side with nontrivial residual XOR translation" {
    const a = t.allocator;
    const input = Layout{ .bases = 2, .lanes = 8, .arcs = &.{ .{ .from = 0, .to = 1, .shift = 7, .widths = &.{ 0, 1, 2, 3, 4, 5, 6, 7 } }, .{ .from = 1, .to = 0, .shift = 6, .widths = &.{ 7, 6, 5, 4, 3, 2, 1, 0 } }, .{ .from = 1, .to = 0, .shift = 4, .widths = &.{ 3, 1, 4, 1, 5, 9, 2, 6 } }, .{ .from = 0, .to = 1, .shift = 1, .widths = &.{ 2, 7, 1, 8, 2, 8, 1, 8 } } } };
    const params = lanes.Parameters{ .reference = 288, .r = 4, .d = 2, .high = 4, .tight = true };
    var choice = try lanes.choose(a, input, 1, params);
    defer choice.deinit();
    var result = try compile(a, input, 1, params, choice, .{});
    defer result.deinit();
    const u = try verify(a, result, input, 1, params, choice, .{});
    try t.expectEqual(2, result.roots);
    try t.expectEqual(4, try result.layout.degree());
    try t.expectEqual(2, result.layout.lanes);
    try t.expectEqual(0, u.cut_width);
    try t.expectEqual(3 * u.bits, u.active_bits);
    try t.expectEqual(3, (try result.path(5)).len);
    try t.expectError(error.SegmentLimit, compile(a, input, 1, params, choice, .{ .max_segments = 2 }));
    try t.expectError(error.FieldLimit, compile(a, input, 1, params, choice, .{ .max_fields = 1 }));
    const segments = try a.dupe(Segment, result.segments);
    defer a.free(segments);
    var bad = result;
    bad.segments = segments;
    segments[0].offset += 1;
    try t.expectError(error.InvalidOffset, verify(a, bad, input, 1, params, choice, .{}));
}

/// Flattened source positions for every wire bit followed by every cut
/// argument. Forced zeros have no source. Shared arguments occur once.
pub const Wiring = struct {
    a: A,
    origin: []const ?usize,
    first: []const usize,
    active: usize,

    pub fn deinit(w: *Wiring) void {
        w.a.free(w.origin);
        w.a.free(w.first);
        w.* = undefined;
    }

    pub fn validate(w: Wiring) !void {
        if (w.active > w.origin.len) return error.InvalidShape;
        for (w.first, 0..) |j, i| {
            if (j >= w.origin.len or w.origin[j] != i) return error.Uncovered;
        }
        for (w.origin, 0..) |o, j| {
            if (o) |i| {
                if (i >= w.first.len) return error.InvalidIndex;
            } else if (j < w.active) return error.InvalidPadding;
        }
    }

    pub fn push(w: Wiring, s: []const u1, y: []u1) !void {
        if (s.len != w.first.len or y.len != w.origin.len) return error.InvalidShape;
        try w.validate();
        for (w.origin, y) |o, *dst| dst.* = if (o) |i| s[i] else 0;
    }

    /// Check copies and padding before writing any decoded bit.
    pub fn pull(w: Wiring, y: []const u1, s: []u1) !void {
        if (s.len != w.first.len or y.len != w.origin.len) return error.InvalidShape;
        try w.validate();
        for (w.origin, y) |o, bit| {
            if (o) |i| {
                if (bit != y[w.first[i]]) return error.InconsistentCopy;
            } else if (bit != 0) return error.InvalidPadding;
        }
        for (w.first, s) |i, *bit| bit.* = y[i];
    }
};

pub fn wiring(a: A, plan: Plan, old: Layout, m: usize, p: lanes.Parameters, choice: lanes.Plan, options: Options, max_bits: usize) !Wiring {
    const report = try verify(a, plan, old, m, p, choice, options);
    const n = try math.add(u128, report.active_bits, report.padded_width);
    if (n > max_bits or report.bits > max_bits) return error.WidthExceeded;
    const starts = try a.alloc(usize, try times(plan.layout.arcs.len, plan.layout.lanes));
    defer a.free(starts);
    var cursor: usize = 0;
    for (plan.layout.arcs, 0..) |arc, e| for (arc.widths, 0..) |w, i| {
        starts[e * plan.layout.lanes + i] = cursor;
        cursor += w;
    };
    const origins = try a.alloc(?usize, @intCast(n));
    errdefer a.free(origins);
    @memset(origins, null);
    const first = try a.alloc(usize, @intCast(report.bits));
    errdefer a.free(first);
    @memset(first, origins.len);
    const old_starts = try a.alloc(usize, plan.fields.len);
    defer a.free(old_starts);
    var source: usize = 0;
    for (old.arcs, 0..) |arc, e| for (arc.widths, 0..) |w, l| {
        const id = e * old.lanes + l;
        old_starts[id] = source;
        for (try plan.path(id)) |s| {
            const at = starts[s.arc * plan.layout.lanes + s.lane] + s.offset;
            for (0..w) |k| {
                origins[at + k] = source + k;
                first[source + k] = @min(first[source + k], at + k);
            }
        }
        source += w;
    };
    const active = cursor;
    for (plan.cuts) |cut| {
        const start = old_starts[cut.field];
        for (0..cut.width) |k| {
            origins[cursor + k] = start + k;
            first[start + k] = cursor + k;
        }
        cursor += cut.padded;
    }
    if (cursor != n or source != report.bits) return error.InvalidShape;
    const result = Wiring{ .a = a, .first = first, .origin = origins, .active = active };
    try result.validate();
    return result;
}

test "shared cut pins, forced zeros and repeated arc bits all have unique values" {
    const a = t.allocator;
    const heavy = [_]usize{ 6, 0, 0, 0 };
    const zero = [_]usize{0} ** 4;
    const one = [_]usize{ 0, 1, 0, 0 };
    var edges: [8]energy.Arc = undefined;
    for (&edges, 0..) |*edge, i| {
        const v = i % 4;
        edge.* = .{ .from = v, .to = (v + 1) % 4, .shift = i % 4, .widths = if (i == 0) &heavy else if (v == 2) &one else &zero };
    }
    const old = Layout{ .bases = 4, .lanes = 4, .arcs = &edges };
    const p = lanes.Parameters{ .reference = 32, .high = 4, .d = 2, .r = 4, .tight = true };
    var x = try lanes.choose(a, old, 0, p);
    defer x.deinit();
    const o = Options{ .cut_padding = 6 };
    var result = try compile(a, old, 0, p, x, o);
    defer result.deinit();
    const stats = try verify(a, result, old, 0, p, x, o);
    try t.expectEqual(2, x.report.exceptional_count);
    try t.expectEqual(6, stats.cut_width);
    try t.expectEqual(144, stats.padded_width);
    try t.expectEqual(6, stats.active_bits);
    try t.expectError(error.PaddingTooShort, compile(a, old, 0, p, x, .{ .cut_padding = 5 }));
    try t.expectError(error.WidthExceeded, wiring(a, result, old, 0, p, x, o, 149));
    var bits = try wiring(a, result, old, 0, p, x, o, 150);
    defer bits.deinit();
    var buf: [150]u1 = undefined;
    var src: [8]u1 = undefined;
    var decoded: [8]u1 = undefined;
    for (0..256) |z| {
        for (&src, 0..) |*u, i| u.* = @truncate(z >> @intCast(i));
        try bits.push(&src, &buf);
        try bits.pull(&buf, &decoded);
        try t.expectEqualSlices(u1, &src, &decoded);
    }
    buf[0] ^= 1;
    try t.expectError(error.InconsistentCopy, bits.pull(&buf, &decoded));
    buf[0] ^= 1;
    buf[149] = 1;
    try t.expectError(error.InvalidPadding, bits.pull(&buf, &decoded));
    const cuts = try a.dupe(Cut, result.cuts);
    defer a.free(cuts);
    var wrong = result;
    wrong.cuts = cuts;
    cuts[0].to.base += 1;
    try t.expectError(error.InvalidCut, verify(a, wrong, old, 0, p, x, o));
}

test "unequal group sizes on a ring preserve every lane and all padding cycles" {
    const a = t.allocator;
    const heavy = [_]usize{15} ** 128;
    const zero = [_]usize{0} ** 128;
    var edges: [32]energy.Arc = undefined;
    for (&edges, 0..) |*e, i| e.* = .{ .from = i, .to = (i + 1) % 32, .shift = 3 * i, .widths = if (i == 0) &heavy else &zero };
    const g = Layout{ .lanes = 128, .bases = 32, .arcs = &edges };
    const p = lanes.Parameters{ .reference = 8192, .d = 8, .r = 64, .high = 64, .tight = true };
    var choice = try lanes.choose(a, g, 1, p);
    defer choice.deinit();
    var plan = try compile(a, g, 1, p, choice, .{});
    defer plan.deinit();
    const report = try verify(a, plan, g, 1, p, choice, .{});
    try t.expectEqual(96, report.grouped);
    try t.expectEqual(48, plan.roots);
    try t.expectEqual(2, plan.layout.lanes);
    try t.expectEqual(1920, report.bits);
    try t.expectEqual(0, report.scaled_tail);
    try t.expectEqual(3, (try plan.path(128)).len);
}
