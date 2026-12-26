//! Fixed sampler tables. Tables may be shared between equally sized
//! groups. The exact finite verifier tests source subsets and counts
//! missed target positions, avoiding a second subset enumeration.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const Plan = @import("probe_plan.zig").Plan;

pub const Table = struct {
    starts: []const usize,
    targets: []const usize,
    pub fn row(t: Table, i: usize) []const usize {
        return t.targets[t.starts[i]..t.starts[i + 1]];
    }
    pub fn validate(t: Table, m: usize) !void {
        if (t.starts.len == 0 or t.starts.len - 1 != m or t.starts[0] != 0 or
            t.starts[m] != t.targets.len) return error.InvalidShape;
        for (t.starts[0..m], t.starts[1..]) |a, b| if (a > b) return error.InvalidIndex;
        for (t.targets) |x| if (x >= m) return error.InvalidIndex;
    }
};

pub const Degrees = struct { outgoing: usize, incoming: usize };

pub const Graph = union(enum) {
    complete,
    sparse: Table,

    pub fn validate(g: Graph, m: usize) !void {
        if (m == 0) return error.InvalidDimension;
        if (g == .sparse) try g.sparse.validate(m);
    }

    pub fn limits(g: Graph, a: Allocator, m: usize) !Degrees {
        try g.validate(m);
        if (g == .complete) return .{ .outgoing = m, .incoming = m };
        const count = try a.alloc(usize, m);
        defer a.free(count);
        @memset(count, 0);
        var d = Degrees{ .outgoing = 0, .incoming = 0 };
        for (0..m) |i| {
            const row = g.sparse.row(i);
            d.outgoing = @max(d.outgoing, row.len);
            for (row) |j| {
                count[j] += 1;
                d.incoming = @max(d.incoming, count[j]);
            }
        }
        return d;
    }

    /// The sampler test is exact and can be exponential for sparse tables.
    /// It is performed on the fixed advice, before processing any tags.
    pub fn covers(g: Graph, a: Allocator, m: usize, cut: usize) !bool {
        try g.validate(m);
        if (cut == 0) return false;
        if (cut > m or g == .complete) return true;
        const indices = try a.alloc(usize, cut);
        defer a.free(indices);
        const seen = try a.alloc(bool, m);
        defer a.free(seen);
        for (indices, 0..) |*x, i| x.* = i;
        while (true) {
            @memset(seen, false);
            var missing = m;
            for (indices) |i| {
                for (g.sparse.row(i)) |j| {
                    if (!seen[j]) {
                        seen[j] = true;
                        missing -= 1;
                    }
                }
                if (missing < cut) break;
            }
            if (missing >= cut) return false;
            var j = cut;
            while (j != 0 and indices[j - 1] == m - cut + j - 1) j -= 1;
            if (j == 0) return true;
            indices[j - 1] += 1;
            while (j < cut) : (j += 1) indices[j] = indices[j - 1] + 1;
        }
    }
};

pub const Pruned = struct {
    starts: []usize,
    targets: []usize,

    /// Remove every target with more than b*degree preimages.
    /// A repeated edge still counts toward its target's load.
    pub fn init(a: Allocator, m: usize, degree: usize, b: usize, raw: []const usize) !Pruned {
        if (m == 0 or b == 0 or degree == 0 or raw.len != try math.mul(usize, m, degree)) return error.InvalidShape;
        const cap = try math.mul(usize, b, degree);
        const count = try a.alloc(usize, m);
        defer a.free(count);
        @memset(count, 0);
        for (raw) |j| {
            if (j >= m) return error.InvalidIndex;
            count[j] += 1;
        }
        const starts = try a.alloc(usize, try math.add(usize, m, 1));
        errdefer a.free(starts);
        var used: usize = 0;
        for (raw, 0..) |j, i| {
            if (i % degree == 0) starts[i / degree] = used;
            if (count[j] <= cap) used += 1;
        }
        starts[m] = used;
        const targets = try a.alloc(usize, used);
        var k: usize = 0;
        for (raw) |j| if (count[j] <= cap) {
            targets[k] = j;
            k += 1;
        };
        return .{ .starts = starts, .targets = targets };
    }
    pub fn graph(p: Pruned) Graph {
        return .{ .sparse = .{ .starts = p.starts, .targets = p.targets } };
    }
    pub fn deinit(p: *Pruned, a: Allocator) void {
        a.free(p.starts);
        a.free(p.targets);
        p.* = undefined;
    }
};

/// ceil(δm) with δ=t^4/(64 k² H₀ C_W). A denominator at least m
/// can be saturated without changing the answer for m>0.
pub fn threshold(p: Plan, k: usize, m: usize) !usize {
    if (k == 0 or m == 0) return error.InvalidDimension;
    const c = p.spec.ratio() catch return 1;
    const h = p.spec.chain(k) catch return 1;
    const d = p.spec.d;
    const den = @as(u128, 64) *| k *| k *| h *| c *| d *| d *| d *| d;
    return 1 + @as(usize, @intCast((m - 1) / den));
}

pub const Joins = struct {
    outer: Graph = .complete,
    central: Graph = .complete,

    pub fn graph(s: Joins, p: Plan, stage: usize) Graph {
        return if (stage == p.levels) s.central else s.outer;
    }
    pub fn validate(s: Joins, p: Plan) !void {
        try s.outer.validate(p.stages[0].width);
        try s.central.validate(p.stages[p.levels].width);
    }
    pub fn verify(s: Joins, a: Allocator, p: Plan, k: usize) !void {
        for ([_]usize{ 0, p.levels }) |j| {
            const m = p.stages[j].width;
            if (!try s.graph(p, j).covers(a, m, try threshold(p, k, m))) return error.MissedSets;
        }
    }
    pub fn limits(s: Joins, a: Allocator, p: Plan) !Degrees {
        const u = try s.outer.limits(a, p.stages[0].width);
        const v = try s.central.limits(a, p.stages[p.levels].width);
        return .{ .outgoing = @max(u.outgoing, v.outgoing), .incoming = @max(u.incoming, v.incoming) };
    }
};

test "pruning enforces the incoming degree and checks exact sampler coverage" {
    const t = std.testing;
    const a = t.allocator;
    var u = try Pruned.init(a, 4, 2, 1, &.{ 0, 1, 0, 2, 0, 3, 3, 1 });
    defer u.deinit(a);
    const g = u.graph();
    try t.expectEqualDeep(Degrees{ .outgoing = 2, .incoming = 2 }, try g.limits(a, 4));
    try t.expect(try g.covers(a, 4, 3));
    try t.expect(!try g.covers(a, 4, 2));
    try t.expect(try g.covers(a, 4, 5));
    const bad = Graph{ .sparse = .{ .starts = &.{ 0, 1, 0 }, .targets = &.{} } };
    try t.expectError(error.InvalidIndex, bad.validate(2));
}

test "small widths still require every singleton pair" {
    const t = std.testing;
    const a = t.allocator;
    var p = try Plan.init(a, 2, 1, .small);
    defer p.deinit(a);
    try t.expectEqual(1, try threshold(p, 1, 4));
    const full = Joins{};
    try full.verify(a, p, 1);
    var u = try Pruned.init(a, 4, 1, 1, &.{ 0, 1, 2, 3 });
    defer u.deinit(a);
    const sparse = Joins{ .outer = u.graph() };
    try t.expectError(error.MissedSets, sparse.verify(a, p, 1));
}
