//! Finite §§10–14 search. A gap on the supplied labelled metrics is
//! necessary for admission here but never substitutes for exact replay.
const std = @import("std");
const A = std.mem.Allocator;
const pg = @import("program.zig");
const acc = @import("accelerator.zig");
const comp = @import("compress.zig");
const routing = @import("routing.zig");
const math = std.math;
const End = struct { gate: usize, leg: usize };
const Wire = struct { ends: [2]End = undefined, n: usize = 0 };
pub const Exchange = struct {
    x: usize,
    y: usize,
    flip_x: bool,
    flip_y: bool,
    gain: f64,
    external_before: usize,
    external_after: usize,
    address_bits: u8,
};
pub const Options = struct {
    samples: acc.Samples,
    // One corner label per gate, in the common order of all sampled metrics.
    sites: []const usize,
    max_rounds: usize = 16,
    trials_per_round: usize = 128,
    max_pins: usize = 10,
};
pub const Plan = struct {
    arena: std.heap.ArenaAllocator,
    changes: []const Exchange,
    rewired: pg.Program,
    contraction: comp.Plan,
    pub fn deinit(self: *Plan) void {
        self.contraction.deinit();
        self.arena.deinit();
        self.* = undefined;
    }
    pub fn verify(self: Plan, a: A, p: pg.Program, o: Options) !void {
        try validate(a, p, o);
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const tmp = arena.allocator();
        const g = try tmp.dupe(pg.Gate, p.gates);
        const cur = pg.Program{ .bits = p.bits, .pins = p.pins, .gates = g };
        var goal = try p.contractWide(a, false, math.maxInt(u128));
        defer goal.deinit();
        if (self.changes.len > o.max_rounds) return error.InvalidTrace;
        for (self.changes) |c| {
            const wires = try index(tmp, cur);
            if (c.x >= p.bits or c.y >= p.bits or c.x >= c.y or wires[c.x].n != 2 or wires[c.y].n != 2) return error.InvalidTrace;
            const expected = try assess(o, wires, c.x, c.y, c.flip_x, c.flip_y) orelse return error.InvalidTrace;
            if (!std.meta.eql(c, expected)) return error.InvalidTrace;
            try apply(a, g, wires, c, o.sites);
            var actual = try cur.contractWide(a, false, math.maxInt(u128));
            defer actual.deinit();
            if (!try actual.eql(goal)) return error.ContractionMismatch;
        }
        if (self.rewired.bits != p.bits or !std.mem.eql(usize, self.rewired.pins, p.pins) or g.len != self.rewired.gates.len) return error.InvalidTrace;
        for (g, self.rewired.gates) |x, y| if (!std.meta.eql(x, y)) return error.InvalidTrace;
        try self.contraction.verify(a);
        var end = try self.contraction.last().evaluateWide(a);
        defer end.deinit();
        var original = try (comp.Step{ .program = p, .exponent = 0 }).evaluateWide(a);
        defer original.deinit();
        if (!try end.eql(original)) return error.ContractionMismatch;
    }
};
fn validate(a: A, p: pg.Program, o: Options) !void {
    try p.validate(a);
    try o.samples.check();
    if (p.pins.len > o.max_pins or p.pins.len >= @bitSizeOf(usize) or o.sites.len != p.gates.len or o.trials_per_round == 0) return error.InvalidShape;
    for (o.sites) |s| if (s >= o.samples.samples[0].n) return error.InvalidIndex;
}
fn index(a: A, p: pg.Program) ![]Wire {
    const wires = try a.alloc(Wire, p.bits);
    @memset(wires, .{});
    for (p.gates, 0..) |g, i| for (g.ids[0..g.arity], 0..) |x, j| {
        wires[x].ends[wires[x].n] = .{ .gate = i, .leg = j };
        wires[x].n += 1;
    };
    return wires;
}
fn assess(o: Options, wires: []const Wire, x: usize, y: usize, fx: bool, fy: bool) !?Exchange {
    const u = wires[x].ends;
    const v = wires[y].ends;
    const a = o.sites[u[@intFromBool(fx)].gate];
    const b = o.sites[u[@intFromBool(!fx)].gate];
    const c = o.sites[v[@intFromBool(fy)].gate];
    const d = o.sites[v[@intFromBool(!fy)].gate];
    var before: usize = 0;
    for (wires) |w| if (w.n == 2 and o.sites[w.ends[0].gate] != o.sites[w.ends[1].gate]) {
        before += 1;
    };
    const old = @as(usize, @intFromBool(a != b)) + @intFromBool(c != d);
    const new = @as(usize, @intFromBool(a != d)) + @intFromBool(c != b);
    if (old <= new) return null;
    var gain = math.inf(f64);
    for (o.samples.samples) |m| {
        const delta = (try m.get(a, b) + try m.get(c, d)) - (try m.get(a, d) + try m.get(c, b));
        if (!math.isFinite(delta) or delta < o.samples.gap) return null;
        gain = @min(gain, delta);
    }
    return .{ .x = x, .y = y, .flip_x = fx, .flip_y = fy, .gain = gain, .external_before = before, .external_after = before - old + new, .address_bits = math.log2_int_ceil(usize, @max(2, before)) };
}
// Split a permutation by the high bit of its input addresses. Each
// subcall has one fewer address bit. Scatter back in original output order.
// Check every level as a tagged call; only the leaves use switches.
fn routeShort(a: A, words: []const u128, tags: []const usize, out: []u128) !void {
    const n = tags.len;
    if (n == 2) {
        @memcpy(out, words);
        var route = try routing.Route.init(a, tags);
        defer route.deinit();
        try route.apply(u128, out);
    } else {
        const half = n / 2;
        const short = try a.alloc(usize, half);
        defer a.free(short);
        const child = try a.alloc(u128, half);
        defer a.free(child);
        for (0..2) |side| {
            var j: usize = 0;
            for (tags) |address| if (address / half == side) {
                if (j >= half) return error.InvalidTrace;
                short[j] = address % half;
                j += 1;
            };
            if (j != half) return error.InvalidTrace;
            try routeShort(a, words[side * half ..][0..half], short, child);
            j = 0;
            for (tags, 0..) |address, i| if (address / half == side) {
                out[i] = child[j];
                j += 1;
            };
        }
    }
    const tag = routing.Tag{ .height = math.log2_int(usize, n), .width = @bitSizeOf(usize) };
    if (!try tag.accepts(a, words, out, tags, true)) return error.InvalidTrace;
}
fn apply(a: A, g: []pg.Gate, wires: []const Wire, c: Exchange, sites: []const usize) !void {
    const n = try math.ceilPowerOfTwo(usize, c.external_before);
    if (n < 2 or math.log2_int(usize, n) != c.address_bits) return error.InvalidTrace;
    const words = try a.alloc(u128, n);
    defer a.free(words);
    @memset(words, 0);
    const out = try a.alloc(u128, n);
    defer a.free(out);
    const tags = try a.alloc(usize, n);
    defer a.free(tags);
    for (tags, 0..) |*v, i| v.* = i;
    var j: usize = 0;
    var x: ?usize = null;
    var y: ?usize = null;
    for (wires, 0..) |w, i| {
        if (w.n != 2 or sites[w.ends[0].gate] == sites[w.ends[1].gate]) continue;
        if (j >= n) return error.InvalidTrace;
        const flip = if (i == c.x) c.flip_x else if (i == c.y) c.flip_y else false;
        const end = w.ends[@intFromBool(flip)];
        words[j] = g[end.gate].ids[end.leg];
        if (i == c.x) x = j;
        if (i == c.y) y = j;
        j += 1;
    }
    if (j != c.external_before or x == null or y == null) return error.InvalidTrace;
    std.mem.swap(usize, &tags[x.?], &tags[y.?]);
    try routeShort(a, words, tags, out);
    const u = wires[c.x].ends[@intFromBool(c.flip_x)];
    const v = wires[c.y].ends[@intFromBool(c.flip_y)];
    g[u.gate].ids[u.leg] = @intCast(out[x.?]);
    g[v.gate].ids[v.leg] = @intCast(out[y.?]);
}
pub fn generate(a: A, p: pg.Program, o: Options) !Plan {
    try validate(a, p, o);
    var pool = std.heap.ArenaAllocator.init(a);
    errdefer pool.deinit();
    const tmp = pool.allocator();
    const g = try tmp.dupe(pg.Gate, p.gates);
    const cur = pg.Program{ .bits = p.bits, .pins = try tmp.dupe(usize, p.pins), .gates = g };
    var goal = try p.contractWide(a, false, math.maxInt(u128));
    defer goal.deinit();
    var steps: std.ArrayList(Exchange) = .empty;
    // Iterative descent: a successful pass strictly removes external bits.
    while (steps.items.len < o.max_rounds) {
        const wires = try index(a, cur);
        defer a.free(wires);
        var best: ?Exchange = null;
        var tried: usize = 0;
        pairs: for (wires, 0..) |u, x| {
            if (u.n != 2) continue;
            for (x + 1..wires.len) |y| {
                if (wires[y].n != 2) continue;
                for ([_]bool{ false, true }) |fy| {
                    const c = try assess(o, wires, x, y, false, fy) orelse continue;
                    if (best != null and best.?.gain >= c.gain) continue;
                    if (tried == o.trials_per_round) break :pairs;
                    tried += 1;
                    try apply(a, g, wires, c, o.sites);
                    var actual = try cur.contractWide(a, false, math.maxInt(u128));
                    defer actual.deinit();
                    if (try actual.eql(goal)) best = c;
                    try apply(a, g, wires, c, o.sites);
                }
            }
        }
        const chosen = best orelse break;
        try apply(a, g, wires, chosen, o.sites);
        try steps.append(tmp, chosen);
    }
    const contraction = try comp.Plan.init(a, cur);
    return .{ .arena = pool, .changes = steps.items, .rewired = cur, .contraction = contraction };
}

test "two strict descent rounds, exact tensor check and tag replay" {
    const t = std.testing;
    const a = t.allocator;
    const samples = acc.Samples{ .k = 1, .gap = 0.5, .flat_corners = .{ .n = 2, .data = &.{ 0, 1, 1, 0 } }, .samples = &.{.{ .n = 4, .data = &.{ 0, 1, 1, 2, 1, 0, 2, 1, 1, 2, 0, 1, 2, 1, 1, 0 } }} };
    const p = pg.Program{ .bits = 6, .pins = &.{ 4, 5 }, .gates = &.{ .pin(0, 0), .pin(1, 0), .pin(0, 0), .pin(1, 0), .pin(2, 0), .pin(3, 0), .pin(2, 0), .pin(3, 0), .equal(4, 5) } };
    const options = Options{ .samples = samples, .sites = &.{ 0, 1, 1, 0, 0, 1, 1, 0, 2 } };
    var plan = try generate(a, p, options);
    defer plan.deinit();
    try plan.verify(a, p, options);
    try t.expectEqual(2, plan.changes.len);
    try t.expectEqual(0, plan.changes[1].external_after);
    try t.expectEqual(2, plan.changes[0].address_bits);
    try t.expectEqual(1, plan.changes[1].address_bits);
    const bad = pg.Program{ .bits = 2, .pins = &.{}, .gates = &.{ .pin(0, 0), .pin(1, 1), .pin(0, 0), .pin(1, 1) } };
    var reject = try generate(a, bad, .{ .samples = samples, .sites = options.sites[0..4] });
    defer reject.deinit();
    try t.expectEqual(0, reject.changes.len);
}
