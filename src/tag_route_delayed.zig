//! §13 packet radix sorting, with explicit calls in both directions.
//! A witness contains all output-to-input addresses and the final source
//! of every slot, including the gaps. No key or payload is machine-sized.
const std = @import("std");
const t = std.testing;
const A = std.mem.Allocator;
const math = std.math;
const model = @import("tag_route_plan.zig");
const digits = @import("tag_sort.zig").encode;

pub const Shape = model.Shape;
pub const Layout = model.Layout;
const Slot = ?usize;

const Records = struct {
    r: Layout,
    data: []const u1,
    round: usize,

    fn raw(v: Records, i: usize) []const u1 {
        return v.data[i * v.r.raw ..][0..v.r.raw];
    }

    fn digit(v: Records, i: Slot) usize {
        const row = v.raw(i orelse return v.r.radix);
        const stop = v.r.shape.key - v.round * v.r.digit;
        var x: usize = 0;
        for (row[stop -| v.r.digit..stop]) |b| x = 2 * x + b;
        return x;
    }

    fn encode(v: Records, id: Slot, dst: []u1) void {
        dst[0] = @intFromBool(id == null);
        if (id) |j| @memcpy(dst[1..], v.raw(j)) else @memset(dst[1..], 0);
    }
};

const Local = struct {
    view: Records,
    list: []const Slot,
    fn before(c: Local, i: usize, j: usize) bool {
        const a = c.view.digit(c.list[i]);
        const b = c.view.digit(c.list[j]);
        return if (a != b) a < b else i < j;
    }
};

const Packets = struct {
    view: Records,
    list: []const Slot,
    count: usize,
    index_bits: usize,
    fn packet(c: Packets, i: usize) []const Slot {
        const b = c.view.r.shape.pack;
        return c.list[i * b ..][0..b];
    }
    fn before(c: Packets, i: usize, j: usize) bool {
        if (i >= c.count or j >= c.count) return i < j;
        const a = c.view.digit(c.packet(i)[0]);
        const b = c.view.digit(c.packet(j)[0]);
        return if (a != b) a < b else i < j;
    }
    fn encode(c: Packets, i: usize, dst: []u1) !void {
        const r = c.view.r;
        @memset(dst, 0);
        dst[0] = @intFromBool(i >= c.count);
        try digits(dst[1 + r.packet ..][0..c.index_bits], i);
        if (i >= c.count) return;
        for (c.packet(i), 0..) |id, j| c.view.encode(id, dst[1 + j * (r.raw + 1) ..][0 .. r.raw + 1]);
    }
};

const Window = struct {
    keys: Packets,
    indices: []const usize,
    fn before(c: Window, i: usize, j: usize) bool {
        return c.keys.before(c.indices[i], c.indices[j]);
    }
};

const Device = struct {
    a: A,
    r: Layout,
    issued: []usize,
    start: usize = 0,
    positions: []usize,
    used: []bool,
    swap: []usize,
    rows: []Slot,
    src: []u1,
    dst: []u1,
    bits: []u1,

    /// Called with the arena for one complete sort.
    fn init(a: A, scratch: A, r: Layout, trace: []usize) !Device {
        const n = r.base;
        const vol = try r.shape.tag.volume();
        return .{ .a = a, .r = r, .issued = trace, .positions = try scratch.alloc(usize, n), .used = try scratch.alloc(bool, n), .swap = try scratch.alloc(usize, n), .rows = try scratch.alloc(Slot, n), .src = try scratch.alloc(u1, vol), .dst = try scratch.alloc(u1, vol), .bits = try scratch.alloc(u1, n * r.shape.tag.height) };
    }

    fn issue(d: *Device, reverse: bool) !void {
        const r = d.r;
        const tag = r.shape.tag;
        if (d.issued.len - d.start < r.base) return error.InvalidAccounting;
        @memset(d.used, false);
        for (d.positions, 0..) |p, i| {
            if (p >= r.base or d.used[p]) return error.InvalidPermutation;
            d.used[p] = true;
            try digits(d.bits[i * tag.height ..][0..tag.height], p);
            const x = if (reverse) i else p;
            const y = if (reverse) p else i;
            @memcpy(d.dst[y * tag.width ..][0..tag.width], d.src[x * tag.width ..][0..tag.width]);
        }
        const ok = if (reverse)
            try tag.acceptsBits(d.a, d.dst, d.src, d.bits, true)
        else
            try tag.acceptsBits(d.a, d.src, d.dst, d.bits, true);
        if (!ok) return error.InvalidTag;
        @memcpy(d.issued[d.start..][0..r.base], d.positions);
        d.start += r.base;
    }

    fn small(d: *Device, view: Records, reverse: bool) !void {
        @memset(d.src, 0);
        const w = d.r.shape.tag.width;
        for (d.rows, 0..) |id, i| view.encode(id, d.src[w * i ..][0 .. d.r.raw + 1]);
        try d.issue(reverse);
    }

    /// The first q rows (including dummies) pass through one stable tag.
    /// The second tag sends each old row to its aligned address in reverse.
    fn group(d: *Device, view: Records, src: []const Slot, dest: []Slot) !void {
        const r = d.r;
        @memset(d.rows, null);
        @memcpy(d.rows[0..src.len], src);
        for (d.positions, 0..) |*id, i| id.* = i;
        const ctx = Local{ .view = view, .list = d.rows };
        std.mem.sort(usize, d.positions[0..r.half], ctx, Local.before);
        try d.small(view, false);
        @memset(d.used, false);
        @memset(dest, null);
        var position: usize = 0;
        var last: usize = 0;
        for (0..r.half) |i| {
            const old = d.positions[i];
            if (i > 0 and !ctx.before(d.positions[i - 1], old)) return error.Unsorted;
            const item = d.rows[old];
            const u = view.digit(item);
            if (u != last) position = std.mem.alignForward(usize, position, r.shape.pack);
            if (position >= dest.len) return error.InvalidAlignment;
            d.used[position] = true;
            d.swap[i] = position;
            dest[position] = item;
            last = u;
            position += 1;
        }
        // The remaining output addresses are increasing, including the
        // slots beyond the common enlarged length.
        var k = r.half;
        for (d.used, 0..) |active, i| if (!active) {
            d.swap[k] = i;
            k += 1;
        };
        if (k != r.base) return error.InvalidAlignment;
        @memcpy(d.positions, d.swap);
        @memset(d.rows, null);
        for (d.positions[0..r.half], 0..) |j, i| d.rows[i] = dest[j];
        try d.small(view, true);
    }

    pub fn sort(d: *Device, ids: []usize, keys: Packets) !void {
        const w = d.r.shape.tag.width;
        for (ids, 0..) |id, i| {
            try keys.encode(id, d.src[i * w ..][0..w]);
            d.positions[i] = i;
        }
        std.mem.sort(usize, d.positions, Window{ .keys = keys, .indices = ids }, Window.before);
        try d.issue(false);
        for (d.positions, 0..) |pos, i| {
            d.swap[i] = ids[pos];
            if (i > 0 and !keys.before(d.swap[i - 1], d.swap[i])) return error.Unsorted;
        }
        @memcpy(ids, d.swap);
    }

    fn advance(d: *Device, view: Records, previous: []const Slot) ![]Slot {
        const r = d.r;
        const p = try r.pass(previous.len);
        const mark = d.start;
        const inside = try d.a.alloc(Slot, p.next);
        defer d.a.free(inside);
        for (0..p.blocks) |u| {
            const start = u * r.half;
            const src = previous[start..][0..@min(previous.len - start, r.half)];
            try d.group(view, src, inside[u * r.aligned ..][0..r.aligned]);
        }
        const keys = Packets{ .list = inside, .view = view, .count = p.packets, .index_bits = math.log2_int(usize, p.network.padded) };
        for (0..p.packets) |i| {
            const pack = keys.packet(i);
            for (pack[1..], 0..) |id, j| {
                if (id != null and (pack[j] == null or view.digit(id) != view.digit(pack[0]))) return error.InvalidAlignment;
            }
        }
        const ids = try d.a.alloc(usize, p.network.padded);
        defer d.a.free(ids);
        for (ids, 0..) |*id, i| id.* = i;
        try p.network.visit(usize, d.a, ids, keys, d);
        if (d.start - mark != (p.local_calls + p.lifted_calls) * r.base) return error.InvalidAccounting;
        const out = try d.a.alloc(Slot, p.next);
        errdefer d.a.free(out);
        for (ids, 0..) |id, i| {
            if (i > 0 and !keys.before(ids[i - 1], id)) return error.Unsorted;
            if (i < p.packets) {
                if (id >= p.packets) return error.LostPacket;
                @memcpy(out[i * r.shape.pack ..][0..r.shape.pack], keys.packet(id));
            } else if (id != i) return error.NoncanonicalPadding;
        }
        return out;
    }
};

pub const Trace = struct {
    allocator: A,
    /// One address per delayed output word, in physical call order.
    addresses: []usize,
    /// Real slots carry their original row index. Gaps are null.
    order: []Slot,

    pub fn deinit(q: *Trace) void {
        q.allocator.free(q.addresses);
        q.allocator.free(q.order);
        q.* = undefined;
    }

    pub fn issue(a: A, s: Shape, data: []const u1, cap: usize) !Trace {
        const r = try s.layout();
        if (r.incidences > cap) return error.CircuitLimit;
        if (data.len != r.io_bits) return error.InvalidShape;
        var pool = std.heap.ArenaAllocator.init(a);
        defer pool.deinit();
        const addresses = try a.alloc(usize, r.slots);
        errdefer a.free(addresses);
        var d = try Device.init(a, pool.allocator(), r, addresses);
        var rows = try a.alloc(Slot, s.count);
        errdefer a.free(rows);
        for (rows, 0..) |*slot, i| slot.* = i;
        for (0..r.passes) |j| {
            const next = try d.advance(.{ .r = r, .data = data, .round = j }, rows);
            a.free(rows);
            rows = next;
        }
        if (d.start != addresses.len or rows.len != r.final) return error.InvalidAccounting;
        var previous: Slot = null;
        var count: usize = 0;
        for (rows) |slot| if (slot) |id| {
            if (previous) |prev| {
                const cmp = std.mem.order(u1, data[prev * r.raw ..][0..s.key], data[id * r.raw ..][0..s.key]);
                if (cmp == .gt or (cmp == .eq and prev >= id)) return error.Unsorted;
            }
            previous = id;
            count += 1;
        };
        if (count != s.count) return error.LostPacket;
        return .{ .allocator = a, .addresses = addresses, .order = rows };
    }

    /// Compare all choices, including padding and complementary addresses.
    /// Equal keys or identical bit strings never authorize a different tag.
    pub fn check(q: Trace, a: A, s: Shape, data: []const u1, cap: usize) !void {
        const r = try s.layout();
        if (q.addresses.len != r.slots or q.order.len != r.final) return error.InvalidShape;
        var expected = try issue(a, s, data, cap);
        defer expected.deinit();
        if (!std.mem.eql(usize, q.addresses, expected.addresses)) return error.InvalidAddress;
        if (!std.mem.eql(Slot, q.order, expected.order)) return error.InvalidAlignment;
    }

    pub fn sorted(q: Trace, a: A, s: Shape, data: []const u1, cap: usize) ![]u1 {
        try q.check(a, s, data, cap);
        const r = try s.layout();
        const out = try a.alloc(u1, data.len);
        var j: usize = 0;
        for (q.order) |slot| if (slot) |id| {
            @memcpy(out[j..][0..r.raw], data[id * r.raw ..][0..r.raw]);
            j += r.raw;
        };
        return out;
    }
};

test "all LSD passes include two local calls, padding and lifted packet sorts" {
    const s = Shape{ .count = 43, .key = 5, .payload = 7, .pack = 2, .tag = .{ .height = 6, .width = 41 } };
    const r = try s.layout();
    const rows = try t.allocator.alloc(u1, r.io_bits);
    defer t.allocator.free(rows);
    for (0..s.count) |i| {
        try digits(rows[r.raw * i ..][0..s.key], (17 * i + 3) % 19);
        try digits(rows[r.raw * i + s.key ..][0..s.payload], i);
    }
    try t.expectError(error.CircuitLimit, Trace.issue(t.allocator, s, rows, r.incidences - 1));
    var q = try Trace.issue(t.allocator, s, rows, r.incidences);
    defer q.deinit();
    const out = try q.sorted(t.allocator, s, rows, r.incidences);
    defer t.allocator.free(out);
    var start: usize = 0;
    for (0..19) |x| for (0..s.count) |i| {
        if ((17 * i + 3) % 19 != x) continue;
        try t.expectEqualSlices(u1, rows[i * r.raw ..][0..r.raw], out[start..][0..r.raw]);
        start += r.raw;
    };
    try t.expectEqual(rows.len, start);
    try t.expectEqual(r.final - s.count, std.mem.countScalar(Slot, q.order, null));
    // Swapping two complementary addresses preserves the permutation and
    // all data values. The suffix must still be strictly increasing.
    std.mem.swap(usize, &q.addresses[r.base + r.half], &q.addresses[r.base + r.half + 1]);
    try t.expectError(error.InvalidAddress, q.check(t.allocator, s, rows, r.incidences));
    std.mem.swap(usize, &q.addresses[r.base + r.half], &q.addresses[r.base + r.half + 1]);
    q.order[0] = null;
    try t.expectError(error.InvalidAlignment, q.check(t.allocator, s, rows, r.incidences));
}

test "unstable duplicates are rejected even when every bit is identical" {
    const s = Shape{ .count = 6, .key = 2, .payload = 0, .pack = 2, .tag = .{ .height = 4, .width = 19 } };
    const r = try s.layout();
    const rows: [12]u1 = @splat(0);
    var q = try Trace.issue(t.allocator, s, &rows, r.incidences);
    defer q.deinit();
    try q.check(t.allocator, s, &rows, r.incidences);
    std.mem.swap(usize, &q.addresses[0], &q.addresses[1]);
    try t.expectError(error.InvalidAddress, q.check(t.allocator, s, &rows, r.incidences));
}

test "a partial high digit, multiple real runs, gaps and nonintegral last blocks" {
    var gen = std.Random.DefaultPrng.init(0x13bbb0);
    for ([_]usize{ 1, 2, 4 }) |pack| for ([_]usize{ 1, 7, 19, 32, 33, 100, 129 }) |n| {
        const s = Shape{ .count = n, .key = 3, .payload = 9, .pack = pack, .tag = .{ .height = 6, .width = 96 } };
        const r = try s.layout();
        const rows = try t.allocator.alloc(u1, r.io_bits);
        defer t.allocator.free(rows);
        for (rows) |*v| v.* = gen.random().int(u1);
        var q = try Trace.issue(t.allocator, s, rows, r.incidences);
        defer q.deinit();
        try q.check(t.allocator, s, rows, r.incidences);
        var i: usize = 0;
        for (0..8) |key| for (0..n) |j| {
            const p = rows[r.raw * j ..];
            if (4 * @as(usize, p[0]) + 2 * @as(usize, p[1]) + p[2] != key) continue;
            while (q.order[i] == null) i += 1;
            try t.expectEqual(j, q.order[i].?);
            i += 1;
        };
    };
}
