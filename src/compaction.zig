//! Lemma 10.2. Ordered incidence lists, fixed before the active set.
//! The main and reserve lists index two disjoint banks of outputs.
//! Graph generation and universal validation are offline operations.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;

pub const Stats = struct {
    main_degree: usize,
    reserve_degree: usize,
    max_fan_in: usize,
    edges: usize,
};
pub const Work = struct {
    greedy: u128 = 0,
    insertions: u128 = 0,
    removals: u128 = 0,
    queued: usize = 0,
    peeled: usize = 0,

    pub fn edgeVisits(w: Work) u128 {
        return w.greedy + w.insertions + w.removals;
    }
};

pub const Matching = struct {
    allocator: Allocator,
    output: []?usize,
    work: Work,

    pub fn deinit(m: *Matching) void {
        m.allocator.free(m.output);
        m.* = undefined;
    }

    /// Independent check of the injection, the activity mask, membership
    /// in the given lists and the claimed upper bounds on counters.
    pub fn verify(m: Matching, a: Allocator, g: Graph, active: []const bool) !void {
        const dim = try g.inspect(a);
        const count = try g.checkActive(active);
        if (m.output.len != active.len) return error.InvalidShape;
        const seen = try a.alloc(bool, g.outputs);
        defer a.free(seen);
        @memset(seen, false);
        var spare: usize = 0;
        var tests: u128 = 0;
        for (active, m.output, 0..) |on, v, i| {
            if (on != (v != null)) return error.InvalidMatching;
            const j = v orelse continue;
            if (j >= g.outputs or seen[j]) return error.InvalidMatching;
            seen[j] = true;
            const row = g.main[i * dim.main_degree ..][0..dim.main_degree];
            if (j < g.front) {
                const p = std.mem.indexOfScalar(usize, row, j) orelse return error.InvalidMatching;
                tests += p + 1;
            } else {
                if (std.mem.indexOfScalar(usize, g.reserve[i * dim.reserve_degree ..][0..dim.reserve_degree], j - g.front) == null) return error.InvalidMatching;
                tests += dim.main_degree;
                spare += 1;
            }
        }
        const edges = @as(u128, spare) * dim.reserve_degree;
        if (m.work.greedy != tests or m.work.peeled != spare or m.work.queued > g.outputs - g.front or
            m.work.queued < spare or m.work.removals != edges or m.work.insertions != edges or
            m.work.edgeVisits() > @as(u128, count) * (dim.main_degree + 2 * @as(u128, dim.reserve_degree))) return error.InvalidCost;
    }
};

pub const Graph = struct {
    inputs: usize,
    outputs: usize,
    front: usize,
    main: []const usize,
    reserve: []const usize,
    fn checkActive(g: Graph, active: []const bool) !usize {
        if (active.len != g.inputs) return error.InvalidShape;
        const n = std.mem.countScalar(bool, active, true);
        if (n > g.outputs / 2) return error.TooManyActive;
        return n;
    }
    pub fn inspect(g: Graph, a: Allocator) !Stats {
        if (g.inputs == 0 or g.outputs == 0 or g.front > g.outputs or
            g.main.len % g.inputs != 0 or g.reserve.len % g.inputs != 0) return error.InvalidShape;
        const counts = try a.alloc(usize, g.outputs);
        defer a.free(counts);
        @memset(counts, 0);
        var peak: usize = 0;
        for (g.main) |v| {
            if (v >= g.front) return error.InvalidIndex;
            counts[v] += 1;
            peak = @max(peak, counts[v]);
        }
        for (g.reserve) |v| {
            if (v >= g.outputs - g.front) return error.InvalidIndex;
            counts[v + g.front] += 1;
            peak = @max(peak, counts[g.front + v]);
        }
        return .{ .main_degree = g.main.len / g.inputs, .reserve_degree = g.reserve.len / g.inputs, .max_fan_in = peak, .edges = try math.add(usize, g.main.len, g.reserve.len) };
    }

    /// Scan rows once. Residual incidences are maintained by a count
    /// and the XOR of their origin indices. A count of one identifies
    /// the surviving row, including if the row index happens to be 0.
    pub fn solve(g: Graph, a: Allocator, active: []const bool) !Matching {
        const count = try g.checkActive(active);
        const stats = try g.inspect(a);
        const result = try a.alloc(?usize, g.inputs);
        errdefer a.free(result);
        @memset(result, null);
        const used = try a.alloc(bool, g.front);
        defer a.free(used);
        @memset(used, false);
        const rear = g.outputs - g.front;
        const Slot = struct { deg: usize = 0, source: usize = 0 };
        const bucket = try a.alloc(Slot, rear);
        defer a.free(bucket);
        @memset(bucket, .{});
        const queue = try a.alloc(usize, rear);
        defer a.free(queue);
        var remain = count;
        var work = Work{};
        for (active, 0..) |on, i| {
            if (!on) continue;
            for (g.main[i * stats.main_degree ..][0..stats.main_degree]) |j| {
                work.greedy += 1;
                if (!used[j]) {
                    result[i] = j;
                    used[j] = true;
                    remain -= 1;
                    break;
                }
            } else {
                for (g.reserve[i * stats.reserve_degree ..][0..stats.reserve_degree]) |j| {
                    bucket[j].deg += 1;
                    bucket[j].source ^= i;
                    work.insertions += 1;
                }
            }
        }
        for (bucket, 0..) |slot, j| if (slot.deg == 1) {
            queue[work.queued] = j;
            work.queued += 1;
        };
        var read: usize = 0;
        while (read < work.queued) : (read += 1) {
            const v = queue[read];
            if (bucket[v].deg == 0) continue;
            const i = bucket[v].source;
            result[i] = v + g.front;
            work.peeled += 1;
            for (g.reserve[i * stats.reserve_degree ..][0..stats.reserve_degree]) |j| {
                bucket[j].deg -= 1;
                bucket[j].source ^= i;
                work.removals += 1;
                if (bucket[j].deg == 1) {
                    queue[work.queued] = j;
                    work.queued += 1;
                }
            }
        }
        if (remain != work.peeled) return error.NoExposedEdge;
        return .{ .allocator = a, .output = result, .work = work };
    }

    /// Sufficient conditions for every activation of size ≤ floor(m/2).
    /// Test the main bank only at threshold+1. Test every nonempty
    /// reserve subset up to the threshold. This is an offline verifier.
    pub fn certify(g: Graph, a: Allocator, threshold: usize, max_subsets: usize) !Certificate {
        var budget = max_subsets;
        return g.certifyWithin(a, threshold, &budget);
    }
    fn certifyWithin(g: Graph, a: Allocator, threshold: usize, budget: *usize) !Certificate {
        const stats = try g.inspect(a);
        const k = @min(g.inputs, g.outputs / 2);
        if (threshold > k) return error.InvalidParameter;
        const buf = try a.alloc(usize, g.outputs);
        defer a.free(buf);
        const items = try a.alloc(usize, @min(k, threshold + 1));
        defer a.free(items);
        var checks: usize = 0;
        for (0..items.len) |idx| {
            const subset = items[0 .. idx + 1];
            const main = idx == threshold;
            const table = if (main) g.main else g.reserve;
            const d = table.len / g.inputs;
            for (subset, 0..) |*v, i| v.* = i;
            while (true) {
                if (budget.* == 0) return error.SubsetLimit;
                budget.* -= 1;
                checks += 1;
                @memset(buf, 0);
                var distinct: usize = 0;
                for (subset) |i| {
                    for (table[i * d ..][0..d]) |v| {
                        distinct += @intFromBool(buf[v] == 0);
                        buf[v] += 1;
                    }
                }
                if (main) {
                    // With t+1 failures, at most k−(t+1) outputs
                    // can already have been used in the main bank.
                    if (distinct <= k - subset.len) return error.InsufficientReach;
                } else if (std.mem.indexOfScalar(usize, buf, 1) == null) return error.NoExposedEdge;
                if (!advance(subset, g.inputs)) break;
            }
        }
        return .{ .threshold = threshold, .checks = checks, .stats = stats };
    }
};

fn advance(values: []usize, n: usize) bool {
    var pos = values.len;
    while (pos > 0) {
        pos -= 1;
        if (values[pos] < n - (values.len - pos)) {
            values[pos] += 1;
            for (values[pos + 1 ..], 1..) |*x, j| x.* = values[pos] + j;
            return true;
        }
    }
    return false;
}

pub const Certificate = struct {
    stats: Stats,
    threshold: usize,
    checks: usize,
};

pub const Owned = struct {
    allocator: Allocator,
    graph: Graph,
    pub fn deinit(o: *Owned) void {
        o.allocator.free(o.graph.main);
        o.allocator.free(o.graph.reserve);
        o.* = undefined;
    }
};

/// Split each old output's incoming edges into chunks of at most cap.
/// Address v retains its first chunk. Extra chunks have private labels.
fn chunks(a: Allocator, links: []const usize, old: usize, new: usize, cap: usize) ![]usize {
    if (cap == 0 or new < old) return error.InvalidParameter;
    const state = try a.alloc(struct { index: usize, size: usize }, old);
    defer a.free(state);
    for (state, 0..) |*s, i| s.* = .{ .index = i, .size = 0 };
    const out = try a.alloc(usize, links.len);
    errdefer a.free(out);
    var fresh = old;
    for (links, out) |v, *x| {
        if (v >= old) return error.InvalidIndex;
        const c = &state[v];
        if (c.size == cap) {
            if (fresh == new) return error.NoSpace;
            c.index = fresh;
            c.size = 0;
            fresh += 1;
        }
        x.* = c.index;
        c.size += 1;
    }
    return out;
}

pub fn split(a: Allocator, src: Graph, front: usize, rear: usize, cap: usize) !Owned {
    _ = try src.inspect(a);
    const total = try math.add(usize, front, rear);
    const main = try chunks(a, src.main, src.front, front, cap);
    errdefer a.free(main);
    const reserve = try chunks(a, src.reserve, src.outputs - src.front, rear, cap);
    return .{ .allocator = a, .graph = .{ .inputs = src.inputs, .outputs = total, .front = front, .main = main, .reserve = reserve } };
}

/// Reproduce the integer constants from the existence proof. For
/// m < 128 the direct complete graph suffices. Above the cutoff the
/// returned figures describe sufficient degrees, not optimal degrees.
pub const Bounds = struct {
    scale: usize,
    primary: usize,
    spare: usize,
    cutoff: usize,
    degree: u256,
    max_fan_in: u256,

    pub fn init(inputs: usize, outputs: usize) !Bounds {
        if (inputs == 0 or outputs == 0) return error.InvalidShape;
        const M = outputs / 16;
        if (M < 8) return .{ .scale = M, .primary = outputs, .spare = 0, .cutoff = 0, .degree = outputs, .max_fan_in = inputs };
        const c: u256 = 1 + (inputs - 1) / M;
        const degree = 8 * (c + 11) * (128 * c);
        return .{ .scale = M, .primary = 11 * M, .spare = 3 * M, .cutoff = @intCast(M / (128 * c)), .degree = degree + 6, .max_fan_in = c * degree };
    }
};

fn sample() Graph {
    return .{ .inputs = 10, .outputs = 9, .front = 4, .main = &([_]usize{ 0, 1 } ** 10), .reserve = &.{ 0, 1, 0, 2, 0, 3, 0, 4, 1, 2, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4 } };
}

test "two banks cover every mask of size at most four, including stale singletons" {
    const t = std.testing;
    const a = t.allocator;
    const g = sample();
    const cert = try g.certify(a, 2, 175);
    try t.expectEqual(175, cert.checks);
    try t.expectError(error.SubsetLimit, g.certify(a, 2, 174));
    try t.expectError(error.InsufficientReach, g.certify(a, 1, 100));
    try t.expectError(error.NoExposedEdge, g.certify(a, 3, 500));
    var stale = false;
    var checked: usize = 0;
    for (0..1024) |mask| {
        var active: [10]bool = undefined;
        for (&active, 0..) |*on, i| on.* = (mask >> @intCast(i)) & 1 == 1;
        if (@popCount(mask) > 4) {
            try t.expectError(error.TooManyActive, g.solve(a, &active));
            continue;
        }
        var out = try g.solve(a, &active);
        defer out.deinit();
        try out.verify(a, g, &active);
        checked += 1;
        stale = stale or out.work.queued > out.work.peeled;
    }
    try t.expectEqual(386, checked);
    try t.expect(stale);
}

test "degree restoration, input validation and deterministic verification" {
    const t = std.testing;
    const a = t.allocator;
    const active = [_]bool{ true, true, true, true, false, false, false, false, false, false };
    const g = sample();
    var out = try g.solve(a, &active);
    defer out.deinit();
    try out.verify(a, g, &active);
    out.output[1] = out.output[0];
    try t.expectError(error.InvalidMatching, out.verify(a, g, &active));
    var capped = try split(a, g, 8, 5, 4);
    defer capped.deinit();
    const shape = try capped.graph.inspect(a);
    try t.expectEqual(4, shape.max_fan_in);
    try t.expectError(error.NoSpace, split(a, g, 5, 5, 4));
    var broken = g;
    broken.front = 1;
    try t.expectError(error.InvalidIndex, broken.solve(a, &active));
    broken = g;
    broken.reserve = &([_]usize{ 1, 1 } ** 10);
    try t.expectError(error.NoExposedEdge, broken.solve(a, &active));
    try t.expectError(error.InvalidParameter, g.certify(a, 6, 100));
    const b = try Bounds.init(math.maxInt(usize), 128);
    try t.expect(b.max_fan_in > b.degree);
}

/// Offline limits apply to the entire search, including all rejected
/// graphs. The edge budget covers both stored banks. Trial one uses
/// balanced primary rows and distinct combinations in the reserve.
/// Subsequent trials visit all ordered incidence lists in lexical order.
pub const Limits = struct {
    max_trials: usize = 256,
    max_subsets: usize = 1_000_000,
    max_edges: usize = 1_000_000,
    max_fan_in: usize = math.maxInt(usize),
};

pub const Shape = struct {
    front: usize,
    main_degree: usize,
    reserve_degree: usize,
    threshold: usize,
};

pub const Advice = struct {
    owned: Owned,
    trials: usize,
    subsets: usize,
    evidence: union(enum) { injection, expanded: Certificate },

    pub fn deinit(p: *Advice) void {
        p.owned.deinit();
        p.* = undefined;
    }

    pub fn verify(p: Advice, a: Allocator) !void {
        const g = p.owned.graph;
        switch (p.evidence) {
            .injection => {
                const stats = try g.inspect(a);
                if (stats.main_degree != 1 or stats.reserve_degree != 0 or stats.max_fan_in != 1) return error.InvalidMatching;
            },
            .expanded => |c| {
                const check = try g.certify(a, c.threshold, c.checks);
                if (!std.meta.eql(c, check)) return error.InvalidCertificate;
            },
        }
    }
};

fn nextTable(table: []usize, width: usize) bool {
    var i = table.len;
    while (i > 0) {
        i -= 1;
        if (table[i] + 1 < width) {
            table[i] += 1;
            return true;
        }
        table[i] = 0;
    }
    return false;
}

fn seedRows(main: []usize, reserve: []usize, s: Shape, rear: usize) void {
    for (main, 0..) |*x, i| x.* = i % s.front;
    const d = s.reserve_degree;
    if (d == 0) return;
    var start: usize = 0;
    while (start < reserve.len) : (start += d) {
        const row = reserve[start..][0..d];
        if (start != 0 and d <= rear) {
            @memcpy(row, reserve[start - d .. start]);
            if (advance(row, rear)) continue;
        }
        for (row, 0..) |*x, i| x.* = i % rear;
    }
}

/// Find a graph certified for *every* allowed activation. An exhausted
/// trial or subset budget conveys no claim of nonexistence.
pub fn search(a: Allocator, inputs: usize, outputs: usize, s: Shape, limits: Limits) !Advice {
    if (inputs == 0 or outputs == 0 or s.front > outputs or s.threshold > @min(inputs, outputs / 2) or
        s.main_degree == 0 or s.front == 0 or (s.reserve_degree > 0 and s.front == outputs)) return error.InvalidShape;
    if (limits.max_trials == 0) return error.TrialLimit;
    const degree = try math.add(usize, s.main_degree, s.reserve_degree);
    if (degree > limits.max_edges / inputs) return error.EdgeLimit;
    const rear = outputs - s.front;
    if (@as(u128, inputs) * s.main_degree > @as(u128, s.front) * limits.max_fan_in or
        @as(u128, inputs) * s.reserve_degree > @as(u128, rear) * limits.max_fan_in) return error.NoAdvice;
    const main = try a.alloc(usize, inputs * s.main_degree);
    errdefer a.free(main);
    const reserve = try a.alloc(usize, inputs * s.reserve_degree);
    errdefer a.free(reserve);
    const g = Graph{ .inputs = inputs, .outputs = outputs, .front = s.front, .main = main, .reserve = reserve };
    var budget = limits.max_subsets;
    for (0..limits.max_trials) |trial| {
        if (trial == 0) {
            seedRows(main, reserve, s, rear);
        } else if (trial == 1) {
            @memset(main, 0);
            @memset(reserve, 0);
        } else if (!nextTable(reserve, rear) and !nextTable(main, s.front)) return error.NoAdvice;
        const stats = try g.inspect(a);
        if (stats.max_fan_in > limits.max_fan_in) continue;
        const cert = g.certifyWithin(a, s.threshold, &budget) catch |err| switch (err) {
            error.NoExposedEdge, error.InsufficientReach => continue,
            else => |e| return e,
        };
        return .{
            .owned = .{ .allocator = a, .graph = g },
            .trials = trial + 1,
            .subsets = limits.max_subsets - budget,
            .evidence = .{ .expanded = cert },
        };
    }
    return error.TrialLimit;
}

/// Automatic advice. Use one private output per input where possible.
/// At small sizes a balanced cyclic list of k = floor(m/2) different
/// labels suffices. Otherwise take the two banks of the Lean proof.
pub fn prepare(a: Allocator, inputs: usize, outputs: usize, limits: Limits) !Advice {
    const b = try Bounds.init(inputs, outputs);
    if (inputs <= outputs) {
        if (limits.max_trials == 0) return error.TrialLimit;
        if (inputs > limits.max_edges) return error.EdgeLimit;
        if (limits.max_fan_in == 0) return error.NoAdvice;
        const main = try a.alloc(usize, inputs);
        errdefer a.free(main);
        for (main, 0..) |*x, i| x.* = i;
        return .{ .owned = .{ .allocator = a, .graph = .{ .inputs = inputs, .outputs = outputs, .front = outputs, .main = main, .reserve = &.{} } }, .trials = 1, .subsets = 0, .evidence = .injection };
    }
    var budget = limits;
    budget.max_fan_in = @intCast(@min(limits.max_fan_in, b.max_fan_in));
    const k = @max(outputs / 2, 1);
    if (k <= b.degree and @as(u128, inputs) * k <= @as(u128, outputs) * budget.max_fan_in)
        return search(a, inputs, outputs, .{ .front = outputs, .main_degree = k, .reserve_degree = 0, .threshold = 0 }, budget);
    if (outputs < 128) return error.NoAdvice;
    const degree = std.math.cast(usize, b.degree - 6) orelse return error.EdgeLimit;
    return search(a, inputs, outputs, .{ .front = b.primary, .main_degree = degree, .reserve_degree = 6, .threshold = b.cutoff }, budget);
}

test "offline search recovers two banks and checks every allowed activation" {
    const t = std.testing;
    const a = t.allocator;
    const s = Shape{ .front = 2, .main_degree = 2, .reserve_degree = 2, .threshold = 2 };
    var p = try search(a, 10, 8, s, .{ .max_trials = 1, .max_subsets = 175 });
    defer p.deinit();
    try p.verify(a);
    try t.expectEqual(175, p.subsets);
    for (0..1024) |mask| {
        if (@popCount(mask) > 4) continue;
        var active: [10]bool = undefined;
        for (&active, 0..) |*on, i| on.* = (mask >> @intCast(i)) & 1 == 1;
        var out = try p.owned.graph.solve(a, &active);
        defer out.deinit();
        try out.verify(a, p.owned.graph, &active);
    }
    try t.expectError(error.SubsetLimit, search(a, 10, 8, s, .{ .max_subsets = 174 }));
    try t.expectError(error.EdgeLimit, search(a, 10, 8, s, .{ .max_edges = 39 }));
    try t.expectError(error.NoAdvice, search(a, 10, 8, s, .{ .max_fan_in = 9 }));
    const impossible = Shape{ .front = 1, .main_degree = 1, .reserve_degree = 0, .threshold = 0 };
    try t.expectError(error.TrialLimit, search(a, 4, 4, impossible, .{ .max_trials = 1 }));
    try t.expectError(error.NoAdvice, search(a, 4, 4, impossible, .{}));
    p.evidence.expanded.stats.edges += 1;
    try t.expectError(error.InvalidCertificate, p.verify(a));
}

test "automatic advice, including small and zero-capacity outputs" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]usize{ 1, 8, 11, 128, 350 }) |m| {
        for ([_]usize{ 1, m, m + 1, 2 * m }) |n| {
            var p = try prepare(a, n, m, .{});
            defer p.deinit();
            try p.verify(a);
            const stats = try p.owned.graph.inspect(a);
            const b = try Bounds.init(n, m);
            try t.expect(stats.max_fan_in <= b.max_fan_in);
            try t.expect(stats.main_degree + stats.reserve_degree <= b.degree);
        }
    }
    try t.expectError(error.EdgeLimit, prepare(a, math.maxInt(usize), 128, .{}));
}
