//! Trivalent delayed sort. Hardware size and every connection depend
//! only on the public shape, even the address checks for inserted gaps.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const logic = @import("tag_word.zig");
const Word = logic.Word;
const Logic = logic.Logic;
const radix = @import("tag_route_delayed.zig");
const model = @import("tag_route_plan.zig");
pub const net = @import("tag_net.zig");

const Device = struct {
    b: *net.Builder,
    l: radix.Layout,
    u: Logic,
    addresses: []const usize,
    cursor: usize = 0,
    round: usize = 0,

    fn word(d: Device, src: Word, i: usize) Word {
        const w = d.l.shape.tag.width;
        return src[i * w ..][0..w];
    }

    fn address(d: *Device) ![]usize {
        const g = d.u.bits;
        const a = d.addresses[d.cursor..][0..d.l.base];
        d.cursor += a.len;
        const ids = try d.b.a.alloc(usize, g * a.len);
        for (a, 0..) |v, i| for (0..g) |j| {
            ids[i * g + j] = try d.b.fresh(@truncate(v >> @intCast(g - 1 - j)));
        };
        return ids;
    }

    fn part(d: Device, row: Word) !Word {
        const end = d.l.shape.key - d.round * d.l.digit;
        const start = end -| d.l.digit;
        const x = try d.b.a.alloc(usize, 1 + end - start);
        x[0] = row[0];
        @memcpy(x[1..], row[1 + start .. 1 + end]);
        return x;
    }

    /// Check lexicographic order by current digit and input position.
    /// Lifted packets keep the position of this pass through all windows.
    fn check(d: Device, old: Word, result: Word, packet: bool, p: usize) !void {
        var previous: ?Word = null;
        for (0..d.l.base) |i| {
            const row = d.word(result, i);
            const field = try d.part(if (packet) row[1..] else row);
            const keys = try d.b.a.alloc(usize, 1 + field.len + p);
            keys[0] = if (packet) row[0] else d.u.zero;
            @memcpy(keys[1..][0..field.len], field);
            const index = if (packet) row[1 + d.l.packet ..][0..p] else old[i * p ..][0..p];
            @memcpy(keys[1 + field.len ..], index);
            if (previous) |v| try d.b.fix(try d.b.lt(v, keys, d.u.zero), 1);
            previous = keys;
        }
    }

    /// Strictly increasing suffix plus bijectivity forces every
    /// complementary address. The prefix is determined by the local scan.
    fn offsets(d: *Device, ordered: Word) !Word {
        const l = d.l;
        const u = d.u;
        const n = l.base;
        const q = l.half;
        const g = u.bits;
        const b = math.log2_int(usize, l.shape.pack);
        const addr = try d.b.a.alloc(usize, n * g);
        var prev = try u.constWord(0);
        @memcpy(addr[0..g], prev);
        const one = try u.constWord(1);
        const stride = try u.constWord(l.shape.pack);
        var last = try d.part(d.word(ordered, 0));
        for (1..q) |i| {
            const partNow = try d.part(d.word(ordered, i));
            const same = try u.eq(last, partNow);
            const succ = try u.add(prev, one, false);
            const first = try d.b.a.dupe(usize, prev);
            @memset(first[g - b ..], u.zero);
            const aligned = try u.add(first, stride, false);
            prev = try u.choose(same, succ, aligned);
            @memcpy(addr[i * g ..][0..g], prev);
            last = partNow;
        }
        for (q..n) |i| {
            const a = d.addresses[d.cursor + i];
            const x = addr[i * g ..][0..g];
            for (x, 0..) |*id, j| id.* = try d.b.fresh(@truncate(a >> @intCast(g - 1 - j)));
            if (i > q) try d.b.fix(try d.b.lt(addr[(i - 1) * g ..][0..g], x, u.zero), 1);
        }
        d.cursor += n;
        return addr;
    }

    fn group(d: *Device, src: []const Word, dest: []Word) !void {
        const l = d.l;
        const b = d.b;
        const t0 = l.shape.tag;
        const w = t0.width;
        const data = try b.a.alloc(usize, try t0.volume());
        @memset(data, d.u.zero);
        for (0..l.base) |i| {
            if (i < src.len) @memcpy(data[w * i ..][0 .. l.raw + 1], src[i]) else data[w * i] = d.u.one;
        }
        const a = try d.address();
        const ordered = try b.tag(t0, data, a);
        try d.check(a, ordered, false, t0.height);
        const rev = try d.offsets(ordered);
        const values = try b.a.alloc(u1, data.len);
        @memset(values, 0);
        for (0..l.base) |j| values[j * w] = 1;
        for (0..l.half) |j| {
            const i: usize = @intCast(d.u.read(rev[j * d.u.bits ..][0..d.u.bits]));
            if (i >= l.aligned) return error.InvalidAlignment;
            for (values[i * w ..][0 .. l.raw + 1], d.word(ordered, j)[0 .. l.raw + 1]) |*v, id| v.* = b.value(id);
        }
        // Every possible slot gets the same guessed data wires. The
        // reverse tag and comparison to ordered force their exact values.
        const placed = try b.a.alloc(usize, data.len);
        @memset(placed, d.u.zero);
        for (dest, 0..) |*out, i| {
            const row = placed[i * w ..][0 .. l.raw + 1];
            for (row, values[i * w ..][0..row.len]) |*id, v| id.* = try b.fresh(v);
            out.* = row;
        }
        for (l.aligned..l.base) |i| placed[i * w] = d.u.one;
        const backward = try b.tag(t0, placed, rev);
        for (ordered, backward) |x, y| try b.equal(x, y);
    }

    pub fn sort(d: *Device, rows: []Word, bits: usize) !void {
        const w = d.l.shape.tag.width;
        const src = try d.b.a.alloc(usize, rows.len * w);
        for (rows, 0..) |row, i| @memcpy(src[i * w ..][0..w], row);
        const y = try d.b.tag(d.l.shape.tag, src, try d.address());
        try d.check(&.{}, y, true, bits);
        for (rows, 0..) |*row, i| row.* = d.word(y, i);
    }

    fn lift(d: *Device, p: model.Pass, inside: []Word) !void {
        const l = d.l;
        const b = d.b;
        const g: usize = math.log2_int(usize, p.network.padded);
        const rows = try b.a.alloc(Word, p.network.padded);
        const stride = l.raw + 1;
        for (rows, 0..) |*out, i| {
            const y = try b.a.alloc(usize, l.shape.tag.width);
            @memset(y, d.u.zero);
            if (i >= p.packets) y[0] = d.u.one else for (0..l.shape.pack) |j| @memcpy(y[1 + j * stride ..][0..stride], inside[i * l.shape.pack + j]);
            for (0..g) |j| y[1 + l.packet + j] = if ((i >> @intCast(g - 1 - j)) & 1 == 0) d.u.zero else d.u.one;
            out.* = y;
        }
        try p.network.visit(Word, b.a, rows, g, d);
        for (rows, 0..) |row, i| {
            try b.fix(row[0], @intFromBool(i >= p.packets));
            if (i >= p.packets) continue;
            for (0..l.shape.pack) |j| inside[i * l.shape.pack + j] = row[1 + j * stride ..][0..stride];
        }
    }
};

/// Inputs contain the raw key and payload. Each result row carries a
/// leading gap flag. Its width is 1 + key + payload, and the number
/// of rows is the public final length, independent of all keys.
pub fn circuit(b: *net.Builder, s: radix.Shape, input: Word, addresses: []const usize) ![]const Word {
    const l = try s.layout();
    if (input.len != l.io_bits or addresses.len != l.slots) return error.InvalidShape;
    if (b.cost > b.cap.incidences or l.incidences > b.cap.incidences - b.cost) return error.CircuitLimit;
    for (addresses) |j| if (j >= l.base) return error.InvalidAddress;
    for (input) |j| if (j >= b.values.items.len) return error.InvalidIndex;
    const u = try Logic.init(b, s.tag.height);
    var d = Device{ .b = b, .u = u, .addresses = addresses, .l = l };
    var current = try b.a.alloc(Word, s.count);
    for (current, 0..) |*v, i| {
        const row = try b.a.alloc(usize, l.raw + 1);
        row[0] = u.zero;
        @memcpy(row[1..], input[i * l.raw ..][0..l.raw]);
        v.* = row;
    }
    for (0..l.passes) |j| {
        const p = try l.pass(current.len);
        d.round = j;
        const next = try b.a.alloc(Word, p.next);
        for (0..p.blocks) |i| {
            const from = i * l.half;
            const src = current[from..][0..@min(l.half, current.len - from)];
            try d.group(src, next[l.aligned * i ..][0..l.aligned]);
        }
        try d.lift(p, next);
        current = next;
    }
    if (d.cursor != addresses.len or current.len != l.final) return error.InvalidAccounting;
    return current;
}

/// Expose the input followed by the entire gapped output. Every exact
/// tagged call, including the backwards calls, is present in the net.
pub fn compile(a: A, s: radix.Shape, input: []const u1, q: radix.Trace, cap: net.Budget) !net.Net {
    try q.check(a, s, input, cap.incidences);
    const l = try s.layout();
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    var b = net.Builder{ .a = arena.allocator(), .cap = cap };
    const src = try b.a.alloc(usize, input.len);
    for (src, input) |*id, v| id.* = try b.open(v);
    const out = try circuit(&b, s, src, q.addresses);
    for (out, q.order) |row, slot| {
        if (b.value(row[0]) != @intFromBool(slot == null)) return error.InvalidOutput;
        try b.expose(row[0]);
        for (row[1..], 0..) |id, j| {
            const bit = if (slot) |i| input[i * l.raw + j] else 0;
            if (b.value(id) != bit) return error.InvalidOutput;
            try b.expose(id);
        }
    }
    const result = b.close(arena);
    if (result.incidences != l.incidences or result.block.calls.len != l.local_calls + l.lifted_calls) return error.InvalidAccounting;
    if (try result.weight(a, result.path) != 1) return error.InvalidAssignment;
    return result;
}

test "trivalent reverse insertion and lifted sort have the same wiring for every key" {
    const a = t.allocator;
    const s = radix.Shape{ .count = 9, .key = 2, .payload = 1, .pack = 2, .tag = .{ .height = 4, .width = 16 } };
    const l = try s.layout();
    const budget = net.Budget{ .wires = 2000000, .gates = 1000000, .incidences = l.incidences };
    var x: [27]u1 = undefined;
    for (&x, 0..) |*v, i| v.* = @truncate(i + i / 3 + i / 5 + i / 11);
    var q = try radix.Trace.issue(a, s, &x, l.incidences);
    defer q.deinit();
    var p = try compile(a, s, &x, q, budget);
    defer p.deinit();
    const pins = try p.pins(a);
    defer a.free(pins);
    try t.expectEqual(l.io_bits + l.final * (l.raw + 1), pins.len);
    try t.expectEqualSlices(u1, &x, pins[0..x.len]);
    for (p.block.calls, 0..) |call, i| {
        const bad = if (i == 1) call.addresses[l.half * s.tag.height] else call.output[0];
        p.path[bad] ^= 1;
        try t.expectEqual(0, try p.weight(a, p.path));
        p.path[bad] ^= 1;
    }
    @memset(&x, 0);
    var q2 = try radix.Trace.issue(a, s, &x, l.incidences);
    defer q2.deinit();
    var r = try compile(a, s, &x, q2, budget);
    defer r.deinit();
    try t.expectEqualSlices(@import("program.zig").Gate, p.block.hardware.gates, r.block.hardware.gates);
    for (p.block.calls, r.block.calls) |u, v| {
        try t.expectEqualSlices(usize, u.input, v.input);
        try t.expectEqualSlices(usize, u.output, v.output);
        try t.expectEqualSlices(usize, u.addresses, v.addresses);
    }
    try t.expectEqual(1, try p.weight(a, r.path));
}

test "the trivalent scan rejects an unordered but bijective complement for identical dummy words" {
    const a = t.allocator;
    const s = radix.Shape{ .count = 3, .key = 1, .payload = 1, .pack = 2, .tag = .{ .height = 4, .width = 12 } };
    const l = try s.layout();
    const budget = net.Budget{ .wires = 2000000, .gates = 1000000, .incidences = l.incidences };
    const x: [6]u1 = @splat(0);
    var q = try radix.Trace.issue(a, s, &x, l.incidences);
    defer q.deinit();
    var expected = try compile(a, s, &x, q, budget);
    defer expected.deinit();
    std.mem.swap(usize, &q.addresses[l.base + l.half], &q.addresses[l.base + l.half + 1]);
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var b = net.Builder{ .a = arena.allocator(), .cap = budget };
    var input: [6]usize = undefined;
    for (&input) |*v| v.* = try b.open(0);
    const out = try circuit(&b, s, &input, q.addresses);
    for (out) |row| for (row) |v| try b.expose(v);
    const bad = b.close(arena);
    try t.expectEqualSlices(@import("program.zig").Gate, expected.block.hardware.gates, bad.block.hardware.gates);
    try t.expectEqual(0, try expected.weight(a, bad.path));
}
