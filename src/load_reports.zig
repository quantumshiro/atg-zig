//! Local and global load reports for §10.7. The public pass takes no lane data.
//! Rows, group moments and stripes include every member of the advice list.
const std = @import("std");
const math = std.math;
const lanes = @import("lanes.zig");
const energy = @import("energy.zig");
const A = std.mem.Allocator;
const t = std.testing;
const Parameters = lanes.Parameters;
const Layout = energy.Layout;

pub const Arc = struct {
    from: usize,
    to: usize,
    shift: usize,
};

/// Bounds count elements rather than bytes. Advice generation uses
/// at most the finite-list bound for the given shear space.
pub const Limits = struct {
    /// Candidate × base × stripe entries.
    stripes: usize,
    /// Candidate × base × lane visits in each private traversal.
    visits: usize,
    /// Arc × lane entries visited to reconstruct the loads.
    fields: usize,
};

/// Blocks partition the bases. A null block map denotes the entire graph.
pub const Header = struct {
    bases: usize,
    width: usize,
    arcs: []const Arc,
    block: ?[]const usize = null,
    overhead: usize,
    params: Parameters,

    /// Copy only public endpoints and translations into caller storage.
    pub fn from(g: Layout, overhead: usize, p: Parameters, edges: []Arc) !Header {
        if (edges.len != g.arcs.len) return error.InvalidShape;
        for (edges, g.arcs) |*e, s| e.* = .{ .from = s.from, .to = s.to, .shift = s.shift };
        return .{ .bases = g.bases, .width = g.lanes, .arcs = edges, .overhead = overhead, .params = p };
    }

    fn checkGraph(h: Header, g: Layout) !void {
        if (h.bases != g.bases or h.width != g.lanes or h.arcs.len != g.arcs.len) return error.GraphMismatch;
        for (h.arcs, g.arcs) |e, r| if (e.from != r.from or e.to != r.to or e.shift != r.shift) return error.GraphMismatch;
    }

    fn index(h: Header, v: usize) usize {
        return if (h.block) |map| map[v] else 0;
    }
    fn schedule(h: Header, a: A, limits: Limits) !Schedule {
        const p = h.params;

        if (h.bases < 2 or h.arcs.len == 0 or h.arcs.len % h.bases != 0 or !math.isPowerOfTwo(h.width)) return error.InvalidShape;
        const d = h.arcs.len / h.bases;
        if (!math.isPowerOfTwo(d)) return error.InvalidDegree;
        if (p.r < 2 or !math.isPowerOfTwo(p.r) or p.high < p.r or !math.isPowerOfTwo(p.high) or h.width < p.high or p.d == 0 or @as(u128, p.d) * p.d > p.r or p.reference == 0) return error.InvalidParameter;
        if (@as(u128, h.arcs.len) * h.width > limits.fields) return error.FieldLimit;
        if (h.block) |map| if (map.len != h.bases) return error.InvalidBlocks;
        const count = try a.alloc([2]usize, h.bases);
        defer a.free(count);
        @memset(count, .{ 0, 0 });
        var blocks: usize = 1;
        for (0..h.bases) |v| {
            const b = h.index(v);
            if (b >= h.bases) return error.InvalidBlocks;
            blocks = @max(blocks, b + 1);
            count[b][0] += 1;
        }
        for (count[0..blocks]) |c| if (c[0] == 0) return error.InvalidBlocks;
        @memset(count, .{ 0, 0 });
        for (h.arcs) |e| {
            if (e.from >= h.bases or e.to >= h.bases or e.from == e.to or e.shift >= h.width) return error.InvalidArc;
            if (h.index(e.from) != h.index(e.to)) return error.CrossBlock;
            count[e.from][0] += 1;
            count[e.to][1] += 1;
        }
        for (count) |c| if (c[0] != d or c[1] != d) return error.InvalidDegree;
        const low = h.width / p.high;
        const affine = @as(u128, p.high - 1) * p.high;
        const work = affine * h.bases;
        if (work > limits.stripes / p.r) return error.StripeLimit;
        if (work > limits.visits / h.width) return error.VisitLimit;
        const z = if (low == 1) 1 else @max(low, p.high);
        var list = try lanes.bias.Advice.init(a, z, p.r);
        errdefer list.deinit();
        const rows = work * list.count();
        if (rows > limits.stripes / p.r) return error.StripeLimit;
        if (rows > limits.visits / h.width) return error.VisitLimit;
        return .{ .h = h, .d = d, .blocks = blocks, .list = list, .size = @intCast(affine * list.count()), .rows = @intCast(rows), .base = try lanes.Transform.init(p.high, low, 1, 0, 0) };
    }
};

const Schedule = struct {
    h: Header,
    d: usize,
    blocks: usize,
    list: lanes.bias.Advice,
    size: usize,
    rows: usize,
    base: lanes.Transform,

    fn transform(s: Schedule, i: usize) !lanes.Transform {
        if (i >= s.size) return error.InvalidOrdinal;
        var tr = s.base;
        tr.multiplier = i / s.list.count() / s.h.params.high + 1;
        tr.offset = i / s.list.count() % s.h.params.high;
        tr.shear = try s.list.get(i % s.list.count());
        return tr;
    }

    /// Compute the largest dyadic sizes compatible with the public means.
    fn relax(s: Schedule, base: []const Stats, sizes: []usize) !usize {
        const p = s.h.params;
        var sum: u256 = 0;
        var squares: u512 = 0;
        for (base, sizes) |b, *x| {
            const norm = @as(u256, b.sum) * s.h.bases;
            if (norm > @as(u256, p.d) * p.reference) return error.MeanTooHigh;
            if (@as(u512, b.sum) * b.sum > @as(u512, b.squares) * s.h.width or
                b.squares > @as(u256, b.sum) * b.sum) return error.BadSquares;
            sum += b.sum;
            squares += b.squares;
            x.* = p.r;
            while (x.* > 1 and norm * x.* > @as(u256, p.r) * p.reference) x.* /= 2;
        }
        if (sum > p.reference) return error.LoadTooHigh;
        const dx = @as(u512, p.d) * p.reference;
        if (squares * s.h.bases * s.h.width > dx * dx) return error.RmsTooHigh;
        var relaxations: usize = 0;
        var again = true;
        while (again) {
            again = false;
            for (s.h.arcs) |arc| {
                for ([_]usize{ arc.from, arc.to }, [_]usize{ arc.to, arc.from }) |u, v| {
                    const bound = @as(u256, 4) * s.d * sizes[u];
                    if (sizes[v] > bound) {
                        sizes[v] = @intCast(bound);
                        relaxations += 1;
                        again = true;
                    }
                }
            }
        }
        return relaxations;
    }
};

pub const Stats = struct {
    sum: u128 = 0,
    squares: u256 = 0,
};
pub const Score = struct {
    exceptional: usize = 0,
    centered: u512 = 0,
};
pub const Block = struct {
    bases: usize = 0,
    sum: u128 = 0,
    squares: u256 = 0,
    max_sum: u128 = 0,
    width: u128 = 0,
};

/// ξ on each graph block. The score for transform i on block b is
/// scores[i * totals.len + b]. Coordinates are zero-based.
pub const Global = struct {
    allocator: A,
    totals: []Block,
    scores: []Score,

    pub fn deinit(x: *Global) void {
        x.allocator.free(x.totals);
        x.allocator.free(x.scores);
        x.* = undefined;
    }
    fn equal(x: Global, y: Global) bool {
        if (x.totals.len != y.totals.len or x.scores.len != y.scores.len) return false;
        for (x.totals, y.totals) |u, v| if (!std.meta.eql(u, v)) return false;
        for (x.scores, y.scores) |u, v| if (!std.meta.eql(u, v)) return false;
        return true;
    }
};

/// τ contains one row per base, one width per arc, and a full table
/// for each transform. All widths are measured before cutting.
pub const Local = struct {
    allocator: A,
    base: []Stats,
    bundles: []u128,
    raw: []u256,
    stripes: []u128,

    pub fn deinit(r: *Local) void {
        r.allocator.free(r.base);
        r.allocator.free(r.bundles);
        r.allocator.free(r.raw);
        r.allocator.free(r.stripes);
        r.* = undefined;
    }

    pub fn generate(a: A, h: Header, g: Layout, limits: Limits) !Local {
        try h.checkGraph(g);
        var s = try h.schedule(a, limits);
        defer s.list.deinit();
        var loads = try g.loads(a, h.overhead);
        defer loads.deinit();
        const base = try a.alloc(Stats, h.bases);
        errdefer a.free(base);
        @memset(base, .{});
        for (base, 0..) |*b, v| for (loads.at(v)) |x| {
            b.sum += x;
            b.squares += @as(u256, x) * x;
        };
        const sizes = try a.alloc(usize, h.bases);
        defer a.free(sizes);
        _ = try s.relax(base, sizes);
        const bundles = try a.alloc(u128, h.arcs.len);
        errdefer a.free(bundles);
        @memset(bundles, 0);
        for (g.arcs, bundles) |e, *u| for (e.widths) |w| {
            u.* += w;
        };
        const raw = try a.alloc(u256, s.rows);
        errdefer a.free(raw);
        const stripes = try a.alloc(u128, s.rows * h.params.r);
        errdefer a.free(stripes);
        @memset(stripes, 0);
        @memset(raw, 0);
        const grouped = try a.alloc(u128, h.width);
        defer a.free(grouped);
        for (0..s.size) |i| {
            const tr = try s.transform(i);
            for (sizes, 0..) |w, v| {
                const j = i * h.bases + v;
                const groups = grouped[0 .. h.width / w];
                @memset(groups, 0);
                for (loads.at(v), 0..) |x, l| {
                    const dest = try tr.new(l);
                    const hi = dest / tr.low;
                    stripes[j * h.params.r + hi % h.params.r] += x;
                    groups[hi / w * tr.low + dest % tr.low] += x;
                }
                for (groups) |y| raw[j] += @as(u256, y) * y;
            }
        }
        return .{ .allocator = a, .base = base, .bundles = bundles, .raw = raw, .stripes = stripes };
    }

    fn shape(r: Local, s: Schedule) !void {
        if (r.base.len != s.h.bases or r.bundles.len != s.h.arcs.len or r.raw.len != s.rows or r.stripes.len != s.rows * s.h.params.r) return error.ReportShape;
    }

    fn slice(r: Local, h: Header, j: usize) []const u128 {
        return r.stripes[j * h.params.r ..][0..h.params.r];
    }

    fn score(r: Local, h: Header, j: usize, w: usize) !Score {
        const row = r.base[j % h.bases];
        var sum: u256 = 0;
        var any = false;
        for (r.slice(h, j)) |x| {
            sum += x;
            if (@as(u256, x) * h.params.r * h.bases > @as(u256, row.sum) * h.bases + h.params.reference) any = true;
        }
        if (sum != row.sum) return error.BadSliceTotal;
        const lhs = @as(u512, h.width) * r.raw[j];
        const rhs = @as(u512, w) * row.sum * row.sum;
        if (lhs < rhs or r.raw[j] > @as(u256, row.sum) * row.sum or r.raw[j] < row.squares or
            r.raw[j] > @as(u512, w) * row.squares) return error.BadMoment;
        return .{ .exceptional = @intFromBool(any), .centered = (lhs - rhs) * h.width };
    }

    fn aggregate(r: Local, a: A, s: Schedule, sizes: []const usize) !Global {
        const h = s.h;
        const totals = try a.alloc(Block, s.blocks);
        errdefer a.free(totals);
        @memset(totals, .{});
        const scores = try a.alloc(Score, s.size * s.blocks);
        errdefer a.free(scores);
        @memset(scores, .{});
        const sums = try a.alloc(u256, h.bases);
        defer a.free(sums);
        @memset(sums, @as(u256, h.width) * h.overhead);
        for (h.arcs, r.bundles) |e, x| {
            sums[e.from] += x;
            sums[e.to] += x;
            totals[h.index(e.from)].width = try math.add(u128, totals[h.index(e.from)].width, x);
        }
        for (r.base, 0..) |b, v| {
            if (sums[v] != b.sum) return error.BundleTotal;
            const part = &totals[h.index(v)];
            part.bases += 1;
            part.sum += b.sum;
            part.squares = try math.add(u256, part.squares, b.squares);
            part.max_sum = @max(part.max_sum, b.sum);
        }
        for (0..s.size) |i| for (sizes, 0..) |w, v| {
            const q = try r.score(h, i * h.bases + v, w);
            const part = &scores[i * s.blocks + h.index(v)];
            part.centered += q.centered;
            part.exceptional += q.exceptional;
        };
        return .{ .allocator = a, .totals = totals, .scores = scores };
    }

    /// Recompute ξ from τ. Neither this function nor issue can read lanes.
    pub fn summarize(r: Local, a: A, h: Header, limits: Limits) !Global {
        var s = try h.schedule(a, limits);
        defer s.list.deinit();
        try r.shape(s);
        const sizes = try a.alloc(usize, h.bases);
        defer a.free(sizes);
        _ = try s.relax(r.base, sizes);
        return r.aggregate(a, s, sizes);
    }

    /// Require equality at all block boundaries, then choose globally.
    pub fn issue(r: Local, a: A, h: Header, limits: Limits, x: Global) !lanes.Plan {
        var s = try h.schedule(a, limits);
        defer s.list.deinit();
        try r.shape(s);
        const sizes = try a.alloc(usize, h.bases);
        errdefer a.free(sizes);
        const steps = try s.relax(r.base, sizes);
        var global = try r.aggregate(a, s, sizes);
        defer global.deinit();
        if (!x.equal(global)) return error.GlobalMismatch;
        var squares: u512 = 0;
        for (x.totals) |b| squares += b.squares;
        const p = h.params;
        const max_bad = @as(u512, p.exceptionFactor()) * h.bases * p.d * p.d * p.r * p.r;
        const max_dev = @as(u512, p.centeredFactor()) * h.width * h.width * squares;
        for (0..s.size) |i| {
            var joint = Score{};
            for (x.scores[i * s.blocks ..][0..s.blocks]) |q| {
                joint.centered += q.centered;
                joint.exceptional += q.exceptional;
            }
            if (joint.centered > max_dev or @as(u512, joint.exceptional) * p.high > max_bad) continue;
            const bits = try a.alloc(bool, h.bases);
            errdefer a.free(bits);
            for (sizes, bits, 0..) |w, *hit, v| hit.* = (try r.score(h, i * h.bases + v, w)).exceptional != 0;
            return .{ .allocator = a, .group_sizes = sizes, .exceptional = bits, .transform = try s.transform(i), .report = .{
                .exceptional_count = joint.exceptional,
                .centered_times_h2 = math.cast(u256, joint.centered) orelse return error.Overflow,
                .tested = i + 1,
                .shear_count = s.list.count(),
                .shear_peak = s.list.peak,
                .relaxations = steps,
            } };
        }
        return error.NoTransform;
    }

    /// Revisit every stripe in destination order. The public choice,
    /// checked local reports and recomputed aggregate must agree.
    pub fn verify(r: Local, a: A, h: Header, limits: Limits, x: Global, g: Layout, plan: lanes.Plan) !lanes.Audit {
        try h.checkGraph(g);
        var actual = try r.issue(a, h, limits, x);
        defer actual.deinit();
        if (!std.meta.eql(actual.transform, plan.transform) or !std.meta.eql(actual.report, plan.report) or
            !std.mem.eql(usize, actual.group_sizes, plan.group_sizes) or !std.mem.eql(bool, actual.exceptional, plan.exceptional)) return error.ChoiceMismatch;
        var s = try h.schedule(a, limits);
        defer s.list.deinit();
        var l = try g.loads(a, h.overhead);
        defer l.deinit();
        for (g.arcs, r.bundles) |e, total| {
            var y: u128 = 0;
            for (e.widths) |w| y += w;
            if (y != total) return error.BundleMismatch;
        }
        for (r.base, 0..) |b, v| {
            var row = Stats{};
            for (l.at(v)) |y| {
                row.sum += y;
                row.squares += @as(u256, y) * y;
            }
            if (!std.meta.eql(b, row)) return error.BaseMismatch;
        }
        const stripes = try a.alloc(u128, h.params.r);
        defer a.free(stripes);
        for (0..s.size) |i| {
            const tr = try s.transform(i);
            for (plan.group_sizes, 0..) |w, v| {
                const j = i * h.bases + v;
                @memset(stripes, 0);
                var moment: u256 = 0;
                const data = l.at(v);
                for (0..h.params.high / w) |chunk| for (0..tr.low) |lo| {
                    var total: u128 = 0;
                    for (0..w) |k| {
                        const hi = chunk * w + k;
                        const y = data[try tr.old(hi * tr.low + lo)];
                        stripes[hi % h.params.r] += y;
                        total += y;
                    }
                    moment += @as(u256, total) * total;
                };
                if (!std.mem.eql(u128, stripes, r.slice(h, j))) return error.StripeMismatch;
                if (moment != r.raw[j]) return error.MomentMismatch;
            }
        }
        return lanes.audit(a, g, h.overhead, h.params, plan);
    }
};

const example = struct {
    const even = [_]usize{ 0, 0, 2, 0, 0, 2, 0, 2 };
    const odd = [_]usize{ 1, 1, 0, 3, 0, 3, 1, 1 };
    const g = Layout{ .bases = 4, .lanes = 8, .arcs = &.{
        .{ .from = 0, .to = 1, .shift = 3, .widths = &even },
        .{ .from = 1, .to = 0, .shift = 4, .widths = &odd },
        .{ .from = 2, .to = 3, .shift = 2, .widths = &odd },
        .{ .from = 3, .to = 2, .shift = 7, .widths = &odd },
    } };
    const p = Parameters{ .reference = 120, .d = 2, .r = 4, .high = 4, .tight = true };
    const limits = Limits{ .stripes = 768, .visits = 1536, .fields = 32 };
};

test "independent public issue and private verification for two graph blocks" {
    const a = t.allocator;
    var arcs: [4]Arc = undefined;
    const g = example.g;
    var h = try Header.from(g, 1, example.p, &arcs);
    h.block = &.{ 0, 0, 1, 1 };
    const l = example.limits;
    var tau = try Local.generate(a, h, g, l);
    defer tau.deinit();
    var xi = try tau.summarize(a, h, l);
    defer xi.deinit();
    try t.expectEqual(2, xi.totals.len);
    try t.expectEqual(96, xi.scores.len);
    try t.expectEqual(16, xi.totals[0].width);
    try t.expectEqual(20, xi.totals[1].width);
    var selected = try tau.issue(a, h, l, xi);
    defer selected.deinit();
    var reference = try lanes.choose(a, g, h.overhead, h.params);
    defer reference.deinit();
    try t.expectEqualDeep(reference, selected);
    const audit = try tau.verify(a, h, l, xi, g, selected);
    try t.expectEqual(104, audit.sum);
    xi.scores[95].exceptional += 1;
    try t.expectError(error.GlobalMismatch, tau.issue(a, h, l, xi));
    xi.scores[95].exceptional -= 1;
    selected.report.tested += 1;
    try t.expectError(error.ChoiceMismatch, tau.verify(a, h, l, xi, g, selected));
    selected.report.tested -= 1;
    tau.stripes[767] += 1;
    try t.expectError(error.BadSliceTotal, tau.issue(a, h, l, xi));
    tau.stripes[766] -= 1;
    var fake = try tau.summarize(a, h, l);
    defer fake.deinit();
    try t.expectError(error.StripeMismatch, tau.verify(a, h, l, fake, g, selected));
}

test "the first 32 candidates fail before a common affine mixer is found" {
    const a = t.allocator;
    const sparse = [_]usize{4} ** 8 ++ [_]usize{0} ** 24;
    const empty = [_]usize{0} ** 32;
    const g = Layout{ .bases = 2, .lanes = 32, .arcs = &.{
        .{ .from = 0, .to = 1, .shift = 0, .widths = &sparse },
        .{ .from = 1, .to = 0, .shift = 0, .widths = &empty },
    } };
    const p = Parameters{ .reference = 64, .d = 2, .r = 8, .high = 32, .tight = true };
    var arcs: [2]Arc = undefined;
    const h = try Header.from(g, 0, p, &arcs);
    const limits = Limits{ .stripes = 32 * 31 * 2 * 8, .visits = 32 * 31 * 2 * 32, .fields = 64 };
    var tau = try Local.generate(a, h, g, limits);
    defer tau.deinit();
    var xi = try tau.summarize(a, h, limits);
    defer xi.deinit();
    var plan = try tau.issue(a, h, limits, xi);
    defer plan.deinit();
    try t.expectEqual(33, plan.report.tested);
    try t.expectEqual(2, plan.transform.multiplier);
    var direct = try lanes.choose(a, g, 0, p);
    defer direct.deinit();
    try t.expectEqualDeep(direct, plan);
    _ = try tau.verify(a, h, limits, xi, g, plan);
    const early = plan.transform;
    plan.transform.offset = 1;
    plan.report.tested += 1;
    _ = try lanes.audit(a, g, 0, p, plan);
    try t.expectError(error.ChoiceMismatch, tau.verify(a, h, limits, xi, g, plan));
    plan.transform = early;
    plan.report.tested -= 1;
    tau.raw[0] -= 1;
    var stale = try tau.summarize(a, h, limits);
    defer stale.deinit();
    try t.expectError(error.MomentMismatch, tau.verify(a, h, limits, stale, g, plan));
}

test "work limits, disconnected blocks, shape and overflow checks" {
    const a = t.allocator;
    const g = example.g;
    var arcs: [4]Arc = undefined;
    var h = try Header.from(g, 1, example.p, &arcs);
    var l = example.limits;
    l.fields -= 1;
    try t.expectError(error.FieldLimit, Local.generate(a, h, g, l));
    l = example.limits;
    l.visits -= 1;
    try t.expectError(error.VisitLimit, Local.generate(a, h, g, l));
    l = example.limits;
    l.stripes -= 1;
    try t.expectError(error.StripeLimit, Local.generate(a, h, g, l));
    l = example.limits;
    h.block = &.{ 0, 1, 1, 0 };
    try t.expectError(error.CrossBlock, Local.generate(a, h, g, l));
    h.block = &.{ 0, 0, 2, 2 };
    try t.expectError(error.InvalidBlocks, Local.generate(a, h, g, l));
    h.block = null;
    var tau = try Local.generate(a, h, g, l);
    defer tau.deinit();
    var malformed = tau;
    malformed.raw = malformed.raw[1..];
    try t.expectError(error.ReportShape, malformed.summarize(a, h, l));
    tau.raw[3] = math.maxInt(u256);
    try t.expectError(error.BadMoment, tau.summarize(a, h, l));
    tau.base[0].squares = math.maxInt(u256);
    try t.expectError(error.BadSquares, tau.summarize(a, h, l));
}

fn allocationScenario(a: A) !void {
    var arcs: [4]Arc = undefined;
    const h = try Header.from(example.g, 1, example.p, &arcs);
    const l = example.limits;
    var tau = try Local.generate(a, h, example.g, l);
    defer tau.deinit();
    var xi = try tau.summarize(a, h, l);
    defer xi.deinit();
    var chosen = try tau.issue(a, h, l, xi);
    defer chosen.deinit();
    _ = try tau.verify(a, h, l, xi, example.g, chosen);
}

test "all report allocations can fail without leaking a partial choice" {
    try t.checkAllAllocationFailures(t.allocator, allocationScenario, .{});
}
