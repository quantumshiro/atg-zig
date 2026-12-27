//! Fixed advice for the interval router in §15. A direct layer consists
//! of at most 96 perfect matchings. The two residual masks use the same
//! certified compaction graph, followed by the next half-size layer.
const std = @import("std");
const math = std.math;
const compact = @import("compaction.zig");
const A = std.mem.Allocator;

pub const Limits = struct {
    compaction: compact.Limits = .{ .max_edges = 4_194_304 },
    seed: u64 = 15,
    /// The full certificate may require enumerating subsets for
    /// noncanonical advice or widths larger than 4096.
    max_subsets: usize = 1_000_000,
};

fn cutoff(n: usize) usize {
    return (n - 1) / 8 + 1;
}

// Multiplication modulo X^6+X+1. The row-overlap certificate checks the
// entire difference table, so no separate irreducibility test is needed.
fn mul(x: usize, y: usize) usize {
    var a = x;
    var b = y;
    var z: usize = 0;
    while (b > 0) : (b >>= 1) {
        if (b & 1 != 0) z ^= a;
        a <<= 1;
        if (a & 64 != 0) a ^= 67;
    }
    return z;
}

/// The lower six input bits encode x. A matching sends (x,y) to
/// (s,y+π(xs)), where s = x+t and π retains log₂(n/64) bits.
fn point(n: usize, i: usize, t: usize) usize {
    const x = i & 63;
    const s = x ^ t;
    const y = i >> 6;
    return s | ((y ^ (mul(x, s) & (n / 64 - 1))) << 6);
}

pub const Level = struct {
    n: usize,
    degree: usize,
    /// Matching-major. The image of i under matching t is row t, column i.
    edges: []usize,
    lower: compact.Advice,

    fn init(a: A, n: usize, l: Limits) !Level {
        const d: usize = if (n < 64) n - cutoff(n) + 1 else if (n <= 4096) 64 else 96;
        var lower = try compact.prepare(a, n, n / 2, l.compaction);
        errdefer lower.deinit();
        const edges = try a.alloc(usize, try math.mul(usize, n, d));
        var gen = std.Random.DefaultPrng.init(l.seed ^ n);
        for (0..d) |t| {
            const e = edges[t * n ..][0..n];
            for (e, 0..) |*v, i| v.* = if (n < 64) (i + t) % n else if (n <= 4096) point(n, i, t) else i;
            if (n > 4096) gen.random().shuffle(usize, e);
        }
        return .{ .n = n, .degree = d, .edges = edges, .lower = lower };
    }

    fn check(s: Level, a: A, n: usize) !void {
        const g = s.lower.owned.graph;
        if (n < 2 or s.n != n or s.degree == 0 or s.degree > 96 or g.inputs != n or g.outputs != n / 2 or
            s.edges.len != try math.mul(usize, n, s.degree)) return error.InvalidAdvice;
        const marks = try a.alloc(bool, n);
        defer a.free(marks);
        for (0..s.degree) |t| {
            @memset(marks, false);
            for (s.edges[t * n ..][0..n]) |j| {
                if (j >= n or marks[j]) return error.InvalidPermutation;
                marks[j] = true;
            }
        }
    }

    /// For q = ceil(n/8), it suffices that every q rows cover more
    /// than n-q outputs. If rows have d distinct neighbors and any two
    /// intersect in at most r, Cauchy-Schwarz gives d²q/(d+r(q-1)).
    fn regular(s: Level) bool {
        const n = s.n;
        const q = cutoff(n);
        if (n < 64) {
            for (0..n) |i| {
                var mask: u64 = 0;
                for (0..s.degree) |t| mask |= @as(u64, 1) << @intCast(s.edges[t * n + i]);
                if (@popCount(mask) <= n - q) return false;
            }
            return true;
        }
        if (n > 4096 or s.degree != 64) return false;
        for (0..s.degree) |t| for (0..n) |i| if (s.edges[t * n + i] != point(n, i, t)) return false;
        // Rows with the same x and different y are disjoint. For each
        // other pair (x,x'), a common output forces π(xs)+π(x's)=y+y'.
        const r = 4096 / n;
        for (0..64) |x| for (0..x) |u| {
            var counts = [_]usize{0} ** 64;
            for (0..64) |v| {
                const delta = (mul(x, v) ^ mul(u, v)) & (n / 64 - 1);
                counts[delta] += 1;
                if (counts[delta] > r) return false;
            }
        };
        return 64 * 64 * q > (n - q) * (64 + r * (q - 1));
    }

    fn certify(s: Level, a: A, budget: *usize) !void {
        try s.lower.verify(a);
        if (s.regular()) return;
        const n = s.n;
        const q = cutoff(n);
        const rows = try a.alloc(usize, q);
        defer a.free(rows);
        const seen = try a.alloc(bool, n);
        defer a.free(seen);
        for (rows, 0..) |*r, i| r.* = i;
        while (true) {
            if (budget.* == 0) return error.SubsetLimit;
            budget.* -= 1;
            @memset(seen, false);
            for (rows) |i| for (0..s.degree) |t| {
                seen[s.edges[t * n + i]] = true;
            };
            if (std.mem.countScalar(bool, seen, false) >= q) return error.InsufficientReach;
            var j = q;
            while (j > 0) {
                j -= 1;
                if (rows[j] < n - q + j) {
                    rows[j] += 1;
                    for (rows[j + 1 ..], 1..) |*r, k| r.* = rows[j] + k;
                    break;
                }
            } else return;
        }
    }
};

pub const Network = struct {
    allocator: A,
    n: usize,
    levels: []Level,

    pub fn deinit(h: *Network) void {
        for (h.levels) |*s| {
            h.allocator.free(s.edges);
            s.lower.deinit();
        }
        h.allocator.free(h.levels);
        h.* = undefined;
    }

    pub fn init(a: A, n: usize, l: Limits) !Network {
        if (n == 0 or !math.isPowerOfTwo(n)) return error.InvalidDimension;
        const levels = try a.alloc(Level, math.log2_int(usize, n));
        var made: usize = 0;
        errdefer {
            for (levels[0..made]) |*s| {
                a.free(s.edges);
                s.lower.deinit();
            }
            a.free(levels);
        }
        var width = n;
        for (levels) |*s| {
            s.* = try .init(a, width, l);
            made += 1;
            width /= 2;
        }
        return .{ .allocator = a, .n = n, .levels = levels };
    }

    /// Offline certificate for every balanced pair of masks.
    pub fn certify(h: Network, a: A, max_subsets: usize) !void {
        try h.check(a);
        var left = max_subsets;
        for (h.levels) |s| try s.certify(a, &left);
    }

    pub fn check(h: Network, a: A) !void {
        if (h.n == 0 or !math.isPowerOfTwo(h.n) or h.levels.len != math.log2_int(usize, h.n)) return error.InvalidAdvice;
        var width = h.n;
        for (h.levels) |s| {
            try s.check(a, width);
            width /= 2;
        }
    }

    pub fn controls(h: Network) !usize {
        var size: usize = 1;
        for (h.levels) |s| {
            const g = s.lower.owned.graph;
            const bank = try math.add(usize, g.main.len, g.reserve.len);
            size = try math.add(usize, size, try math.add(usize, s.edges.len, try math.mul(usize, 2, bank)));
        }
        return size;
    }

    /// Decode the switch bits alone. Reject dangling paths, duplicate
    /// choices and unused signals, including noncanonical spare matches.
    pub fn replay(h: Network, a: A, bits: []const u1) ![]?usize {
        try h.check(a);
        if (bits.len != try h.controls()) return error.InvalidControls;
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const m = arena.allocator();
        const settings = try m.alloc(Switches, h.levels.len);
        var k: usize = 0;
        for (h.levels, settings) |s, *c| {
            const g = s.lower.owned.graph;
            _ = try g.inspect(m);
            c.direct = try vacant(m, s.n);
            c.enter = try vacant(m, s.n);
            c.exit = try vacant(m, s.n);
            for (0..s.degree) |t| for (0..s.n) |i| {
                if (bits[k] != 0) try set(&c.direct[i], t);
                k += 1;
            };
            for ([_][]?usize{ c.enter, c.exit }) |locations| {
                for ([_][]const usize{ g.main, g.reserve }, [_]usize{ 0, g.front }) |bank, offset| {
                    for (bank, 0..) |v, j| {
                        if (bits[k] != 0) try set(&locations[j / (bank.len / s.n)], offset + v);
                        k += 1;
                    }
                }
            }
        }
        const order = try decode(m, h, settings, bits[k] != 0);
        const left = try m.alloc(bool, h.n);
        const right = try m.alloc(bool, h.n);
        @memset(left, false);
        for (order, right) |v, *on| {
            on.* = v != null;
            if (v) |i| {
                if (left[i]) return error.BrokenPath;
                left[i] = true;
            }
        }
        var expected = try h.connect(a, left, right);
        defer expected.deinit();
        const canonical = try m.alloc(u1, bits.len);
        try expected.write(h, canonical);
        if (!std.mem.eql(u1, bits, canonical)) return error.InvalidControls;
        return a.dupe(?usize, order);
    }

    /// Route one balanced pair. This checks the actual residual size at
    /// every level even when no universal certificate was requested.
    pub fn connect(h: Network, a: A, inputs: []const bool, outputs: []const bool) !Paths {
        try h.check(a);
        if (inputs.len != h.n or outputs.len != h.n or
            std.mem.countScalar(bool, inputs, true) != std.mem.countScalar(bool, outputs, true)) return error.Unbalanced;
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        const m = arena.allocator();
        const settings = try m.alloc(Switches, h.levels.len);
        var left = try m.dupe(bool, inputs);
        var right = try m.dupe(bool, outputs);
        var visits: u128 = 0;
        for (h.levels, settings) |s, *c| {
            const direct = try m.alloc(?usize, s.n);
            @memset(direct, null);
            for (left, 0..) |on, i| {
                if (!on) continue;
                for (0..s.degree) |t| {
                    visits += 1;
                    const j = s.edges[t * s.n + i];
                    if (!right[j]) continue;
                    left[i] = false;
                    right[j] = false;
                    direct[i] = t;
                    break;
                }
            }
            if (std.mem.countScalar(bool, left, true) >= cutoff(s.n)) return error.InsufficientReach;
            const g = s.lower.owned.graph;
            const first = try g.solve(m, left);
            const last = try g.solve(m, right);
            try first.verify(m, g, left);
            try last.verify(m, g, right);
            visits += first.work.edgeVisits() + last.work.edgeVisits();
            c.* = .{ .direct = direct, .enter = first.output, .exit = last.output };
            left = try m.alloc(bool, s.n / 2);
            right = try m.alloc(bool, s.n / 2);
            @memset(left, false);
            @memset(right, false);
            for (first.output) |v| if (v) |j| {
                left[j] = true;
            };
            for (last.output) |v| if (v) |j| {
                right[j] = true;
            };
        }
        if (left[0] != right[0]) return error.Unbalanced;
        const order = try decode(m, h, settings, left[0]);
        const used = try m.alloc(bool, h.n);
        @memset(used, false);
        for (outputs, order) |on, v| {
            if (on != (v != null)) return error.BrokenPath;
            if (v) |i| {
                if (used[i]) return error.BrokenPath;
                used[i] = true;
            }
        }
        if (!std.mem.eql(bool, used, inputs)) return error.BrokenPath;
        return .{ .arena = arena, .levels = settings, .terminal = left[0], .order = order, .edge_visits = visits };
    }
};

fn vacant(a: A, n: usize) ![]?usize {
    const result = try a.alloc(?usize, n);
    @memset(result, null);
    return result;
}

fn set(place: *?usize, x: usize) !void {
    if (place.* != null) return error.InvalidControls;
    place.* = x;
}

pub const Switches = struct {
    direct: []?usize,
    enter: []?usize,
    exit: []?usize,
};

fn decode(a: A, h: Network, cs: []const Switches, terminal: bool) ![]?usize {
    var order = try a.alloc(?usize, 1);
    order[0] = if (terminal) 0 else null;
    var k = cs.len;
    while (k > 0) {
        k -= 1;
        const s = h.levels[k];
        const c = cs[k];
        const out = try a.alloc(?usize, s.n);
        const inv = try a.alloc(?usize, s.n / 2);
        @memset(out, null);
        @memset(inv, null);
        for (c.direct, c.enter, 0..) |d, e, i| {
            if (d) |t| {
                const j = s.edges[t * s.n + i];
                if (e != null or out[j] != null) return error.BrokenPath;
                out[j] = i;
            } else if (e) |j| {
                if (inv[j] != null) return error.BrokenPath;
                inv[j] = i;
            }
        }
        for (c.exit, 0..) |v, j| if (v) |k0| {
            if (out[j] != null) return error.BrokenPath;
            const entry = order[k0] orelse return error.BrokenPath;
            out[j] = inv[entry] orelse return error.BrokenPath;
        };
        order = out;
    }
    return order;
}

pub const Paths = struct {
    arena: std.heap.ArenaAllocator,
    levels: []Switches,
    terminal: bool,
    /// A selected output carries the indicated input.
    order: []?usize,
    edge_visits: u128,

    pub fn deinit(p: *Paths) void {
        p.arena.deinit();
        p.* = undefined;
    }

    /// One control bit per actual edge with a fixed order shared by
    /// all demands. If two edges coincide, only the first can be on.
    pub fn write(p: Paths, h: Network, bits: []u1) !void {
        if (h.levels.len != p.levels.len or bits.len != try h.controls()) return error.InvalidControls;
        @memset(bits, 0);
        var k: usize = 0;
        for (h.levels, p.levels) |s, c| {
            if (s.n == 0 or c.direct.len != s.n or c.enter.len != s.n or c.exit.len != s.n or s.edges.len != try math.mul(usize, s.n, s.degree))
                return error.InvalidControls;
            const g = s.lower.owned.graph;
            for (c.direct, 0..) |v, i| if (v) |t| {
                if (t >= s.degree) return error.InvalidControls;
                bits[k + t * s.n + i] = 1;
            };
            k += s.edges.len;
            for ([_][]?usize{ c.enter, c.exit }) |locations| {
                for (locations, 0..) |v, i| if (v) |j| {
                    const bank = if (j < g.front) g.main else g.reserve;
                    const offset = if (j < g.front) 0 else g.main.len;
                    const target = if (j < g.front) j else j - g.front;
                    const d = bank.len / s.n;
                    const slot = std.mem.indexOfScalar(usize, bank[d * i ..][0..d], target) orelse return error.InvalidControls;
                    bits[k + offset + d * i + slot] = 1;
                };
                k += g.main.len + g.reserve.len;
            }
        }
        bits[k] = @intFromBool(p.terminal);
    }

    pub fn verify(p: Paths, a: A, h: Network, inputs: []const bool, outputs: []const bool) !void {
        var q = try h.connect(a, inputs, outputs);
        defer q.deinit();
        if (p.levels.len != q.levels.len or p.terminal != q.terminal or p.edge_visits != q.edge_visits or
            !std.mem.eql(?usize, p.order, q.order)) return error.BrokenPath;
        for (p.levels, q.levels) |x, y| {
            if (!std.mem.eql(?usize, x.direct, y.direct) or !std.mem.eql(?usize, x.enter, y.enter) or
                !std.mem.eql(?usize, x.exit, y.exit)) return error.BrokenPath;
        }
    }
};

test "balanced selections recurse through actual compacted paths" {
    const t = std.testing;
    const a = t.allocator;
    var h = try Network.init(a, 16, .{});
    defer h.deinit();
    try h.certify(a, 0);
    var left = [_]bool{false} ** 16;
    var right = left;
    left[0] = true;
    right[15] = true;
    var p = try h.connect(a, &left, &right);
    defer p.deinit();
    try p.verify(a, h, &left, &right);
    try t.expectEqual(0, p.order[15].?);
    try t.expect(p.levels[0].enter[0] != null);
    const signals = try a.alloc(u1, try h.controls());
    defer a.free(signals);
    try p.write(h, signals);
    const replay = try h.replay(a, signals);
    defer a.free(replay);
    try t.expectEqualSlices(?usize, p.order, replay);
    signals[signals.len - 1] ^= 1;
    try t.expectError(error.InvalidControls, h.replay(a, signals));
    p.levels[0].enter[0] = null;
    try t.expectError(error.BrokenPath, p.verify(a, h, &left, &right));
    right[0] = true;
    try t.expectError(error.Unbalanced, h.connect(a, &left, &right));
    h.levels[0].edges[0] = 1;
    try t.expectError(error.InvalidPermutation, h.certify(a, 100));
}

test "projected incidence matchings hit every pair using a row-overlap bound" {
    const t = std.testing;
    const a = t.allocator;
    var h = try Network.init(a, 128, .{});
    defer h.deinit();
    try h.certify(a, 0);
    var left: [128]bool = undefined;
    var right: [128]bool = undefined;
    for (&left, &right, 0..) |*x, *y, i| {
        x.* = i % 2 == 0;
        y.* = i >= 64;
    }
    var p = try h.connect(a, &left, &right);
    defer p.deinit();
    try p.verify(a, h, &left, &right);
    for (p.order, 0..) |v, j| if (j >= 64) {
        try t.expect(v.? % 2 == 0);
    } else try t.expect(v == null);
    @memcpy(h.levels[0].edges[128..256], h.levels[0].edges[0..128]);
    try t.expectError(error.SubsetLimit, h.certify(a, 0));
}
