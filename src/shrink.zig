//! One six-point substitution, §10. Packed groups, argument lengths,
//! energy estimates, and output topology use the same occurrence order.
//! Output parallel arcs are kept as runs until the caller expands them.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const Q = @import("algebra.zig").Rational;
const energy = @import("energy.zig");
const slots = @import("slots.zig");
const grid = @import("grid.zig");
const hist = @import("histogram.zig");
const six = energy.six;

fn nat(x: anytype) !Q {
    return Q.int(math.cast(i128, x) orelse return error.Overflow);
}
fn sq(x: usize) u256 {
    return @as(u256, x) * x;
}
fn cost(x: [2]usize) u256 {
    return 3 * sq(x[0]) + sq(x[1]);
}
/// Four consecutive supplies in units of 31/80 of the squared norm.
pub fn sum4(w: *const [4]usize) u256 {
    return 10 * sq(w[0]) + 20 * sq(w[1]) + 6 * sq(w[2]) + 5 * sq(w[3]);
}
fn fraction(x: u256) !Q {
    return (try nat(x)).mul(try Q.init(31, 80));
}

pub const Position = struct { wire: slots.Wire, bit: usize };
pub const DemandBit = struct { occurrence: usize, ab: bool, bit: usize };

pub const Input = struct {
    allocator: A,
    packing: slots.Plan,
    layout: energy.Layout,
    /// AB and CD widths for each occurrence, then the next lane.
    widths: [][2]usize,
    splits: []energy.Split,
    /// Prefixes of the old AB fields within each bundle.
    start: []usize,
    old_y2: u256,
    demand_y2: u256,

    pub fn deinit(p: *Input) void {
        p.packing.deinit();
        p.allocator.free(p.widths);
        p.allocator.free(p.splits);
        p.allocator.free(p.start);
        p.* = undefined;
    }
    pub fn init(a: A, g: energy.Layout, max_wires: usize) !Input {
        const count = try math.mul(usize, g.arcs.len, g.lanes);
        if (count > max_wires) return error.FieldLimit;
        var p = try slots.Plan.init(a, g);
        errdefer p.deinit();
        const s = p.shape;
        const widths = try a.alloc([2]usize, count / 4 * 3);
        errdefer a.free(widths);
        const splits = try a.alloc(energy.Split, count / s.K);
        errdefer a.free(splits);
        const start = try a.alloc(usize, count / 4);
        errdefer a.free(start);
        var result = Input{ .allocator = a, .packing = p, .layout = g, .widths = widths, .splits = splits, .start = start, .old_y2 = 0, .demand_y2 = 0 };
        var orig: u256 = 0;
        var next: u256 = 0;
        for (splits, 0..) |*split, k| {
            const b = result.group(k);
            var width: usize = 0;
            for (0..s.K / 4) |i| {
                const w = try p.wire(.{ .bundle = b, .kind = .ab, .index = i });
                const len = g.arcs[w.arc].widths[w.lane];
                start[k * (s.K / 4) + i] = width;
                width = try math.add(usize, width, len);
                orig += sq(len);
            }
            split.* = try energy.Split.init(width, s.Q);
            for (0..s.Q) |i| {
                const w = try p.wire(.{ .bundle = b, .kind = .cd, .index = i, .reverse = i >= s.K / 2 });
                const len = g.arcs[w.arc].widths[w.lane];
                const v = [2]usize{ try split.widthAt(i), len };
                widths[k * s.Q + i] = v;
                orig += sq(len);
                next += cost(v);
            }
        }
        if (4 * next > 4 * orig + 3 * @as(u256, widths.len)) return error.DemandEnergy;
        result.old_y2 = try math.mul(u256, orig, count);
        result.demand_y2 = try math.mul(u256, next, count);
        return result;
    }
    fn group(p: Input, k: usize) slots.Bundle {
        const s = p.packing.shape;
        return .{ .arc = k / s.residual / s.tags, .tag = (k / s.residual) % s.tags, .g = k % s.residual };
    }
    fn index(p: Input, b: slots.Bundle) usize {
        const s = p.packing.shape;
        return (b.arc * s.tags + b.tag) * s.residual + b.g;
    }
    pub fn rounded(p: Input, a: A, i: usize, d: usize, m: usize) !grid.Demand {
        if (i >= p.widths.len) return error.InvalidIndex;
        return grid.Demand.init(a, &six.demand, &p.widths[i], d, m);
    }
    /// Find the demand coordinate of an old bit even if a balanced
    /// split cuts the middle of a field.
    pub fn toDemand(p: Input, x: Position) !DemandBit {
        const t = try p.packing.locate(x.wire);
        if (x.bit >= p.layout.arcs[x.wire.arc].widths[x.wire.lane]) return error.InvalidIndex;
        const s = p.packing.shape;
        const k = p.index(t.bundle);
        if (t.kind == .cd) return .{ .occurrence = k * s.Q + t.index, .ab = false, .bit = x.bit };
        const off = p.start[k * (s.K / 4) + t.index] + x.bit;
        const split = p.splits[k];
        const long = (split.base + 1) * split.rem;
        if (off < long) return .{ .occurrence = k * s.Q + off / (split.base + 1), .ab = true, .bit = off % (split.base + 1) };
        return .{ .occurrence = k * s.Q + split.rem + (off - long) / split.base, .ab = true, .bit = (off - long) % split.base };
    }
    pub fn toSource(p: Input, x: DemandBit) !Position {
        const s = p.packing.shape;
        if (x.occurrence >= p.widths.len or x.bit >= p.widths[x.occurrence][@intFromBool(!x.ab)]) return error.InvalidIndex;
        const k = x.occurrence / s.Q;
        const i = x.occurrence % s.Q;
        const b = p.group(k);
        if (!x.ab) {
            const w = try p.packing.wire(.{ .bundle = b, .kind = .cd, .index = i, .reverse = i >= s.K / 2 });
            return .{ .wire = w, .bit = x.bit };
        }
        const split = p.splits[k];
        const off = split.base * i + @min(i, split.rem) + x.bit;
        const starts = p.start[k * (s.K / 4) ..][0 .. s.K / 4];
        var lo: usize = 0;
        var hi: usize = starts.len;
        while (hi > lo + 1) {
            const mid = lo + (hi - lo) / 2;
            if (starts[mid] <= off) lo = mid else hi = mid;
        }
        const w = try p.packing.wire(.{ .bundle = b, .kind = .ab, .index = lo });
        return .{ .wire = w, .bit = off - starts[lo] };
    }
    /// Empty old fields still occur in the permutation, even if there
    /// is no bit to carry. This check examines both levels.
    pub fn verify(p: Input, max_bits: usize) !void {
        try p.packing.verify();
        var left = max_bits;
        var seen: u128 = 0;
        for (p.layout.arcs, 0..) |arc, i| for (arc.widths, 0..) |w, lane| {
            const wire = slots.Wire{ .arc = i, .lane = lane };
            if (!std.meta.eql(wire, try p.packing.wire(try p.packing.locate(wire)))) return error.InvalidAssignment;
            if (w > left) return error.BitLimit;
            left -= w;
            for (0..w) |b| {
                const x = Position{ .wire = wire, .bit = b };
                if (!std.meta.eql(x, try p.toSource(try p.toDemand(x)))) return error.InvalidAssignment;
            }
            seen += w;
        };
        var total: u128 = 0;
        for (p.widths) |v| total += @as(u128, v[0]) + v[1];
        if (total != seen) return error.InvalidAssignment;
    }
};

pub const Row = struct {
    supply: [8]usize,
    high: usize = 0,
    low: usize = 0,

    pub fn fromHistogram(h: hist.Histogram) !Row {
        if (h.widths.len != 8) return error.InvalidShape;
        return .{ .supply = h.widths[0..8].*, .high = h.high, .low = h.low };
    }
    pub fn check(r: Row, v: [2]usize, b: Bounds) !void {
        if (b.m == 0) return error.InvalidParameter;
        const f = try math.add(usize, r.high, r.low);
        if (f % b.m != 0 or sq(f -| b.m) > cost(v)) return error.InvalidCorrection;
        const max = try (try b.j.mul(try nat(cost(v)))).add(try b.c.mul(try nat(sq(b.m) + sq(f))));
        if ((try fraction(sum4(r.supply[0..4]) + sum4(r.supply[4..8]))).order(max) == .gt) return error.InvalidSupply;
    }
};

pub const Bounds = struct {
    m: usize,
    j: Q,
    c: Q,
    pub fn factor(b: Bounds) !Q {
        if (b.m == 0 or b.c.num < 0 or b.c.den <= 0 or b.j.den <= 0) return error.InvalidParameter;
        return six.shrink(b.j, try Q.init(1, 1024));
    }
};

/// Both placements are evaluated before any identifications or
/// subdivisions. One choice is shared by every component in the layout.
pub const Energy = struct {
    placement: slots.Choice,
    kept: Q,
    local: Q,
    new_y2: u256,
    factor: Q,
    error_term: Q,
    upper: Q,
    correction_squares: u256,

    pub fn init(p: Input, rows: []const Row, b: Bounds) !Energy {
        return initScaled(p, rows, b, 1);
    }

    pub fn initScaled(p: Input, rows: []const Row, b: Bounds, scale: usize) !Energy {
        if (scale == 0 or !math.isPowerOfTwo(scale)) return error.InvalidDegree;
        if (rows.len != p.widths.len) return error.InvalidShape;
        const factor = try b.factor();
        const fields = try math.mul(usize, p.layout.arcs.len, p.layout.lanes);
        const extended = try math.mul(usize, fields, try math.mul(usize, 256, scale));
        var first: u256 = 0;
        var second: u256 = 0;
        var corrections: u256 = 0;
        for (rows, p.widths) |r, v| {
            try r.check(v, b);
            first += sum4(r.supply[4..8]);
            second += sum4(r.supply[0..4]);
            corrections += sq(r.high + r.low);
        }
        const offset: usize = if (first <= second) 4 else 0;
        var squares: u256 = 0;
        for (rows) |r| for (parts, 0..) |count, i| {
            const split = try energy.Split.init(r.supply[offset + i], try math.mul(usize, count, scale));
            squares += split.squares();
        };
        const y2 = try math.mul(u256, squares, extended);
        const demand_round = try factor.mul(try Q.init(try math.mul(i128, 3, try math.mul(i128, fields, rows.len)), 4));
        const residue = try nat(sq(b.m) * rows.len + corrections);
        const weight = try (try Q.init(512, 1023)).mul(Q.int(fields));
        const coding = try (try weight.mul(b.c)).mul(residue);
        const split_round = try (try nat(sq(extended))).div(Q.int(4));
        const error_term = try (try demand_round.add(coding)).add(split_round);
        const upper = try (try factor.mul(try nat(p.old_y2))).add(error_term);
        if ((try nat(y2)).order(upper) == .gt) return error.InvalidBound;
        return .{ .placement = if (first <= second) .first else .second, .kept = try fraction(@min(first, second)), .local = try fraction(@max(first, second)), .new_y2 = y2, .factor = factor, .error_term = error_term, .upper = upper, .correction_squares = corrections };
    }
};

/// floor(256 q) in the common order of both supply groups.
/// Every relative mass retains exactly 1023/1024 of its value.
pub const parts = [4]usize{ 66, 33, 110, 132 };

pub const Run = struct {
    from: usize,
    to: usize,
    shift: usize,
    out: usize = 0,
    in: usize = 0,
    global: usize = 0,
    count: usize,
    /// Index at the representative lane of the AB bundle, null for
    /// cyclic padding. The remaining lanes advance by Q occurrences.
    occurrence: ?usize,
    source_shift: usize,
    kind: usize,
};

pub const Wiring = struct {
    allocator: A,
    sites: usize,
    lanes: usize,
    degree: usize,
    scale: usize = 1,
    stride: usize,
    rows: []const Row,
    runs: []const Run,
    accounting: Energy,

    pub fn deinit(w: *Wiring) void {
        w.allocator.free(w.runs);
        w.* = undefined;
    }

    /// Width of one parallel arc, indexed at its source lane.
    pub fn width(w: Wiring, id: usize, part: usize, lane: usize) !usize {
        if (id >= w.runs.len or lane >= w.lanes) return error.InvalidIndex;
        const r = w.runs[id];
        if (part >= r.count) return error.InvalidIndex;
        const base = r.occurrence orelse return 0;
        const i = base + (lane ^ r.source_shift) * w.stride;
        const split = try energy.Split.init(w.rows[i].supply[r.kind], r.count);
        return split.widthAt(part);
    }
    pub fn locate(w: Wiring, arc: usize) !struct { run: usize, part: usize } {
        if (arc >= w.sites * w.degree) return error.InvalidArc;
        var lo: usize = 0;
        var hi: usize = w.runs.len;
        while (hi > lo + 1) {
            const mid = lo + (hi - lo) / 2;
            if (w.runs[mid].global <= arc) lo = mid else hi = mid;
        }
        return .{ .run = lo, .part = arc - w.runs[lo].global };
    }
    /// Fully materialize an ordinary energy.Layout only on request.
    pub fn expand(w: Wiring, a: A, limit: usize) !Expanded {
        const n = try math.mul(usize, w.sites, w.degree);
        const fields = try math.mul(usize, n, w.lanes);
        if (fields > limit) return error.FieldLimit;
        const arcs = try a.alloc(energy.Arc, n);
        errdefer a.free(arcs);
        const data = try a.alloc(usize, fields);
        errdefer a.free(data);
        for (w.runs, 0..) |r, id| for (0..r.count) |part| {
            const j = r.global + part;
            const row = data[j * w.lanes ..][0..w.lanes];
            for (row, 0..) |*v, lane| v.* = try w.width(id, part, lane);
            arcs[j] = .{ .from = r.from, .to = r.to, .shift = r.shift, .widths = row };
        };
        return .{ .allocator = a, .data = data, .layout = .{ .bases = w.sites, .lanes = w.lanes, .arcs = arcs } };
    }
    pub fn verify(w: Wiring, a: A) !void {
        if (w.scale == 0 or !math.isPowerOfTwo(w.scale)) return error.InvalidDegree;
        const totals = try a.alloc([2]usize, w.sites);
        defer a.free(totals);
        @memset(totals, .{ 0, 0 });
        var full: usize = 0;
        var squares: u256 = 0;
        for (w.runs, 0..) |r, id| {
            if (r.from == r.to or r.from >= w.sites or r.to >= w.sites or r.shift >= w.lanes or r.source_shift >= w.lanes or r.count == 0 or r.kind >= 8) return error.InvalidRun;
            if (r.global != full or r.out != totals[r.from][0] or r.in != totals[r.to][1]) return error.InvalidSlot;
            full = try math.add(usize, full, r.count);
            totals[r.from][0] += r.count;
            totals[r.to][1] += r.count;
            if (r.occurrence) |base| {
                if (r.count != try math.mul(usize, parts[r.kind % 4], w.scale) or (w.accounting.placement == .first) != (r.kind >= 4))
                    return error.InvalidRun;
                for (0..w.lanes) |lane| {
                    const k = try math.add(usize, base, try math.mul(usize, lane ^ r.source_shift, w.stride));
                    if (k >= w.rows.len) return error.InvalidRun;
                    const n = w.rows[k].supply[r.kind];
                    const b = try w.width(id, r.count - 1, lane);
                    const hi = try w.width(id, 0, lane);
                    if (hi < b or hi - b > 1 or b * r.count + n % r.count != n) return error.InvalidSplit;
                    squares += sq(b) * (r.count - n % r.count) + sq(hi) * (n % r.count);
                }
            }
        }
        for (totals) |pair| if (pair[0] != w.degree or pair[1] != w.degree) return error.InvalidDegree;
        if (try math.mul(u256, squares, try math.mul(usize, full, w.lanes)) != w.accounting.new_y2) return error.InvalidBound;
    }
};

pub const Expanded = struct {
    allocator: A,
    layout: energy.Layout,
    data: []usize,
    pub fn deinit(x: *Expanded) void {
        x.allocator.free(x.layout.arcs);
        x.allocator.free(x.data);
        x.* = undefined;
    }
};

/// A compressed output graph with independent incoming and outgoing
/// slot numbers. Its order is arc, tag, CD index, type and subdivision.
/// The order is independent of the widths and of unconsumed lane bits.
pub fn compile(a: A, p: Input, rows: []const Row, b: Bounds) !Wiring {
    return compileScaled(a, p, rows, b, 1);
}

/// Multiply every slot group by the same power of two. This permits
/// the final shrink to land on a prescribed port order. Apply the
/// balanced split directly at the final multiplicity.
pub fn compileScaled(a: A, p: Input, rows: []const Row, b: Bounds, scale: usize) !Wiring {
    const report = try Energy.initScaled(p, rows, b, scale);
    const s = p.packing.shape;
    const n = p.packing.bases();
    const degree = try math.mul(usize, try math.mul(usize, 256, scale), try math.mul(usize, s.K, s.d));
    const totals = try a.alloc([2]usize, n);
    defer a.free(totals);
    @memset(totals, .{ 0, 0 });
    const unpadded = try math.mul(usize, 4, rows.len / s.residual);
    const runs = try a.alloc(Run, try math.add(usize, unpadded, n));
    errdefer a.free(runs);
    var count: usize = 0;
    const placement = six.Placement{ .choice = if (report.placement == .first) 1 else 2, .retained = report.kept, .local = report.local };
    const offset: usize = if (report.placement == .first) 4 else 0;
    for (0..p.splits.len / s.residual) |k| {
        const x = k * s.residual;
        const bundle = p.group(x);
        for (0..s.Q) |i| {
            const roles = try p.packing.roles(bundle, i, report.placement);
            const pos = [_]slots.Vertex{ roles.a, roles.b, roles.d };
            for (parts, 0..) |num, j| {
                const kind = offset + j;
                const edge = six.supply[kind];
                const u = pos[try placement.image(edge.u)];
                const v = pos[try placement.image(edge.v)];
                if (u.base == v.base) return error.Collision;
                runs[count] = .{ .from = u.base, .to = v.base, .shift = u.lane ^ v.lane, .count = try math.mul(usize, num, scale), .occurrence = x * s.Q + i, .source_shift = u.lane, .kind = kind };
                count += 1;
            }
        }
    }
    const empty = degree / 1024;
    for (0..n) |v| {
        const next = (v / s.tags) * s.tags + (v % s.tags + 1) % s.tags;
        runs[count] = .{ .from = v, .to = next, .shift = 0, .count = empty, .occurrence = null, .source_shift = 0, .kind = 0 };
        count += 1;
    }
    var full: usize = 0;
    for (runs) |*r| {
        r.out = totals[r.from][0];
        r.in = totals[r.to][1];
        r.global = full;
        totals[r.from][0] += r.count;
        totals[r.to][1] += r.count;
        full = try math.add(usize, full, r.count);
    }
    const result = Wiring{ .allocator = a, .sites = n, .lanes = s.residual, .degree = degree, .scale = scale, .stride = s.Q, .rows = rows, .runs = runs, .accounting = report };
    try result.verify(a);
    return result;
}

test "all bits round-trip through bundles and regular output runs without allocating millions of arcs" {
    const t = std.testing;
    const a = t.allocator;
    const n = try slots.Shape.minimum(2);
    const widths = try a.alloc(usize, n);
    defer a.free(widths);
    for (widths, 0..) |*w, i| w.* = (17 * i) % 6;
    var arcs: [4]energy.Arc = undefined;
    for (&arcs, 0..) |*e, i| e.* = .{ .from = i % 2, .to = 1 - i % 2, .shift = (i * 1083) % n, .widths = widths };
    var p = try Input.init(a, .{ .arcs = &arcs, .bases = 2, .lanes = n }, 4 * n);
    defer p.deinit();
    try p.verify(32 * n);
    try t.expectError(error.BitLimit, p.verify(1));
    const rows = try a.alloc(Row, p.widths.len);
    defer a.free(rows);
    @memset(rows, .{ .supply = .{ 0, 1, 0, 0, 0, 0, 0, 0 } });
    rows[127] = .{ .supply = .{ 66, 33, 110, 132, 66, 33, 110, 132 }, .high = 1 };
    const b = Bounds{ .m = 1, .j = try Q.init(63, 32), .c = Q.int(100000) };
    var w = try compile(a, p, rows, b);
    defer w.deinit();
    try t.expectError(error.InvalidDegree, compileScaled(a, p, rows, b, 3));
    try t.expectError(error.InvalidDegree, compileScaled(a, p, rows, b, 0));
    var scaled = try compileScaled(a, p, rows, b, 4);
    defer scaled.deinit();
    try t.expectEqual(w.degree * 4, scaled.degree);
    try t.expectEqual(w.accounting.factor, scaled.accounting.factor);
    try t.expectEqual(w.accounting.new_y2 * 4, scaled.accounting.new_y2);
    try t.expectEqual(w.runs.len, scaled.runs.len);
    for (w.runs, scaled.runs) |x, y| {
        try t.expectEqual(x.count * 4, y.count);
        try t.expectEqual(x.global * 4, y.global);
    }
    try t.expectEqual(slots.Choice.first, w.accounting.placement);
    try t.expectEqual(32768, w.degree);
    try t.expectEqual(4_194_304, w.degree * w.sites);
    try t.expectEqual(49_280, w.runs.len);
    try t.expectEqual(@as(u256, 341) * 4194304, w.accounting.new_y2);
    try t.expect(w.accounting.factor.eql(try Q.init(1008, 1023)));
    try t.expectError(error.FieldLimit, w.expand(a, 4194303));
    for (w.runs, 0..) |r, i| {
        const loc = try w.locate(r.global + r.count - 1);
        try t.expectEqual(i, loc.run);
        try t.expectEqual(r.count - 1, loc.part);
    }
    try t.expectError(error.InvalidCorrection, (Row{ .supply = @splat(0), .high = 27 }).check(.{ 0, 0 }, b));
    try t.expectError(error.InvalidSupply, (Row{ .supply = @splat(1000) }).check(.{ 0, 0 }, b));
}

test "the second placement keeps the other four edges, even across different lane shifts" {
    const a = std.testing.allocator;
    const n = 2 * try slots.Shape.minimum(2);
    const widths = try a.alloc(usize, n);
    defer a.free(widths);
    @memset(widths, 0);
    var arcs: [4]energy.Arc = undefined;
    for (&arcs, 0..) |*e, i| e.* = .{ .from = i % 2, .to = 1 - i % 2, .shift = (i * 1083) % n, .widths = widths };
    var p = try Input.init(a, .{ .arcs = &arcs, .bases = 2, .lanes = n }, 4 * n);
    defer p.deinit();
    const rows = try a.alloc(Row, p.widths.len);
    defer a.free(rows);
    for (rows, 0..) |*row, i| row.* = .{ .supply = .{ i % 3, 0, 0, 0, 0, 2, 0, 0 } };
    var w = try compile(a, p, rows, .{ .m = 4, .j = try Q.init(63, 32), .c = Q.int(5) });
    defer w.deinit();
    try std.testing.expectEqual(slots.Choice.second, w.accounting.placement);
    try std.testing.expect(w.accounting.kept.order(w.accounting.local) == .lt);
    for (w.runs, 0..) |r, id| {
        if (r.occurrence) |i| {
            if (r.kind != 0) continue;
            for (0..w.lanes) |g| {
                const lane = g ^ r.source_shift;
                const actual = try w.width(id, 0, lane) + try w.width(id, 1, lane);
                try std.testing.expectEqual(rows[i + g * w.stride].supply[0], actual);
            }
        }
    }
}
