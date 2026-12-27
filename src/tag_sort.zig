//! Stable sorting with shared, nonswitchable tags in §11.
//! A record is a key followed by an arbitrary binary payload.
//! The circuit and the trace checker use the same fixed permutations.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const t = std.testing;
const column = @import("columnsort.zig");
const rtl = @import("routing.zig");

fn plus(x: usize, y: usize) !usize {
    return math.add(usize, x, y);
}
fn mul(x: usize, y: usize) !usize {
    return math.mul(usize, x, y);
}

pub const Shape = struct {
    count: usize,
    key: usize,
    payload: usize,
    tag: rtl.Tag,

    /// One position bit string also distinguishes all padding rows.
    pub fn layout(s: Shape) !Layout {
        const n = try s.tag.len();
        if (s.tag.height < 4 or s.tag.width < s.tag.height) return error.InvalidShape;
        const plan = try column.Plan.init(@max(n, s.count), n);
        try plan.verify();
        const p = math.log2_int(usize, plan.padded);
        const raw = try plus(s.key, s.payload);
        if (raw == 0) return error.InvalidShape;
        const stride = try plus(raw, 1 + @as(usize, p));
        const fields = try math.divCeil(usize, stride, s.tag.height);
        const calls = math.cast(usize, plan.stats.calls) orelse return error.Overflow;
        const entries = try mul(calls, n);
        const volumes = try mul(try mul(entries, fields), s.tag.width);
        return .{ .shape = s, .plan = plan, .index_bits = p, .stride = stride, .raw = raw, .io_bits = try mul(raw, s.count), .guesses = entries, .fields = fields, .calls = try mul(calls, fields), .volume = volumes, .address_bits = try mul(entries, s.tag.height) };
    }
};

pub const Layout = struct {
    shape: Shape,
    plan: column.Plan,
    index_bits: usize,
    stride: usize,
    raw: usize,
    io_bits: usize,
    /// Number of distinct addresses, shared by all fields.
    guesses: usize,
    fields: usize,
    calls: usize,
    volume: usize,
    address_bits: usize,

    pub fn validate(l: Layout) !void {
        if (!std.meta.eql(l, try l.shape.layout())) return error.InvalidLayout;
    }
    /// Every data field occupies g low bits of a w-bit word.
    /// Include all copied addresses, inputs and outputs in the budget.
    pub fn incidences(l: Layout) !usize {
        return plus(try mul(l.volume, 2), try mul(l.address_bits, l.fields));
    }

    fn logical(l: Layout, input: []const u1, i: usize, j: usize) u1 {
        const s = l.shape;
        if (j == 0) return @intFromBool(i >= s.count);
        const k = j - 1;
        if (k >= s.key and k < s.key + l.index_bits) return @truncate(i >> @intCast(s.key + l.index_bits - 1 - k));
        if (i >= s.count or j >= l.stride) return 0;
        return input[i * l.raw + ifKey(k, s.key, l.index_bits)];
    }
    fn ifKey(k: usize, key: usize, bits: usize) usize {
        return if (k < key) k else k - bits;
    }

    fn word(l: Layout, input: []const u1, i: usize, field: usize, out: []u1) void {
        const g: usize = l.shape.tag.height;
        @memset(out[0 .. out.len - g], 0);
        for (out[out.len - g ..], 0..) |*d, j| d.* = l.logical(input, i, field * g + j);
    }
};

const Order = struct {
    input: []const u1,
    layout: Layout,
    fn earlier(o: Order, i: usize, j: usize) bool {
        const l = o.layout;
        if (i >= l.shape.count or j >= l.shape.count) return i < j;
        const a = o.input[i * l.raw ..][0..l.shape.key];
        const b = o.input[j * l.raw ..][0..l.shape.key];
        for (a, b) |x, y| if (x != y) return x < y;
        return i < j;
    }
};
const Local = struct {
    order: Order,
    ids: []const usize,
    fn earlier(s: Local, i: usize, j: usize) bool {
        return s.order.earlier(s.ids[i], s.ids[j]);
    }
};

pub fn encode(dst: []u1, n: u128) !void {
    if (dst.len < 128 and n >> @intCast(dst.len) != 0) return error.WordTooSmall;
    var v = n;
    var i = dst.len;
    while (i != 0) {
        i -= 1;
        dst[i] = @truncate(v);
        v >>= 1;
    }
}

const Device = struct {
    a: A,
    offset: usize = 0,
    claimed: []const usize,
    write: ?[]usize,
    words: []u1,
    moved: []u1,
    addresses: []u1,
    scratch: []usize,

    pub fn sort(d: *Device, ids: []usize, o: Order) !void {
        const l = o.layout;
        const tag = l.shape.tag;
        const n = ids.len;
        if (n != l.plan.base or d.offset > d.claimed.len or n > d.claimed.len - d.offset) return error.InvalidLayout;
        const picks = d.claimed[d.offset..][0..n];
        if (d.write) |dest| {
            const v = dest[d.offset..][0..n];
            for (v, 0..) |*x, i| x.* = i;
            std.mem.sort(usize, v, Local{ .order = o, .ids = ids }, Local.earlier);
        }
        d.offset += n;
        for (picks, 0..) |pos, i| {
            if (pos >= n) return error.InvalidAddress;
            try encode(d.addresses[i * tag.height ..][0..tag.height], pos);
            d.scratch[i] = ids[pos];
        }
        // Read every field through exactly the same source tags.
        for (0..l.fields) |field| {
            for (ids, d.scratch, 0..) |src, dst, i| {
                const start = i * tag.width;
                l.word(o.input, src, field, d.words[start..][0..tag.width]);
                l.word(o.input, dst, field, d.moved[start..][0..tag.width]);
            }
            if (!try tag.acceptsBits(d.a, d.words, d.moved, d.addresses, true)) return error.InvalidTag;
        }
        for (1..n) |i| if (!o.earlier(d.scratch[i - 1], d.scratch[i])) return error.Unsorted;
        @memcpy(ids, d.scratch);
    }
};

pub const Trace = struct {
    allocator: A,
    layout: Layout,
    /// Each consecutive group of 2^g entries forms one output-to-input
    /// permutation. All fields share those entries.
    addresses: []usize,
    output: []u1,

    pub fn deinit(q: *Trace) void {
        q.allocator.free(q.addresses);
        q.allocator.free(q.output);
        q.* = undefined;
    }

    pub fn issue(a: A, s: Shape, input: []const u1, max_incidences: usize) !Trace {
        const l = try s.layout();
        if (input.len != l.io_bits) return error.InvalidShape;
        if (try l.incidences() > max_incidences) return error.CircuitLimit;
        const addresses = try a.alloc(usize, l.guesses);
        errdefer a.free(addresses);
        const output = try a.alloc(u1, l.io_bits);
        errdefer a.free(output);
        const q = Trace{ .allocator = a, .layout = l, .addresses = addresses, .output = output };
        try q.visit(a, input, true);
        return q;
    }
    pub fn check(q: Trace, a: A, s: Shape, input: []const u1, max_incidences: usize) !void {
        if (!std.meta.eql(q.layout, try s.layout())) return error.InvalidLayout;
        if (try q.layout.incidences() > max_incidences) return error.CircuitLimit;
        try q.visit(a, input, false);
    }
    fn visit(q: Trace, a: A, input: []const u1, write: bool) !void {
        const l = q.layout;
        if (input.len != l.io_bits or q.output.len != l.io_bits or q.addresses.len != l.guesses) return error.InvalidShape;
        const tag = l.shape.tag;
        const n = l.plan.base;
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const alloc = arena.allocator();
        const order = Order{ .input = input, .layout = l };
        const ids = try alloc.alloc(usize, l.plan.padded);
        for (ids, 0..) |*p, i| p.* = i;
        const vol = try tag.volume();
        var d = Device{ .a = a, .claimed = q.addresses, .write = if (write) q.addresses else null, .words = try alloc.alloc(u1, vol), .moved = try alloc.alloc(u1, vol), .addresses = try alloc.alloc(u1, try mul(n, tag.height)), .scratch = try alloc.alloc(usize, n) };
        try l.plan.visit(usize, alloc, ids, order, &d);
        if (d.offset != l.guesses) return error.InvalidLayout;
        for (ids, 0..) |from, i| {
            if (i > 0 and !order.earlier(ids[i - 1], from)) return error.Unsorted;
            if (i >= l.shape.count) continue;
            if (from >= l.shape.count) return error.Sentinel;
            const row = input[from * l.raw ..][0..l.raw];
            const dst = q.output[i * l.raw ..][0..l.raw];
            if (write) @memcpy(dst, row) else if (!std.mem.eql(u1, dst, row)) return error.InvalidOutput;
        }
    }
};

test "field tags are shared and no equal-key order is guessed twice" {
    const a = t.allocator;
    for ([_]usize{ 0, 1, 2, 15, 16, 17, 53, 99, 257 }) |n| {
        const shape = Shape{ .count = n, .key = 2, .payload = 9, .tag = .{ .height = 4, .width = 13 } };
        const l = try shape.layout();
        const x = try a.alloc(u1, l.io_bits);
        defer a.free(x);
        for (0..n) |i| {
            try encode(x[i * l.raw ..][0..2], (i * 3 + 1) % 4);
            try encode(x[i * l.raw + 2 ..][0..9], i);
        }
        const cap = try l.incidences();
        try t.expectError(error.CircuitLimit, Trace.issue(a, shape, x, cap - 1));
        var q = try Trace.issue(a, shape, x, cap);
        defer q.deinit();
        try q.check(a, shape, x, cap);
        var k: usize = 0;
        for (0..4) |j| for (0..n) |i| {
            if ((i * 3 + 1) % 4 != j) continue;
            try t.expectEqualSlices(u1, x[i * l.raw ..][0..l.raw], q.output[k..][0..l.raw]);
            k += l.raw;
        };
        try t.expectEqual(x.len, k);
        const old = q.addresses[0];
        q.addresses[0] = q.addresses[1];
        try t.expectError(error.InvalidTag, q.check(a, shape, x, cap));
        q.addresses[0] = old;
        std.mem.swap(usize, &q.addresses[0], &q.addresses[1]);
        try t.expectError(error.Unsorted, q.check(a, shape, x, cap));
        std.mem.swap(usize, &q.addresses[0], &q.addresses[1]);
        if (n > 0) {
            q.output[0] ^= 1;
            try t.expectError(error.InvalidOutput, q.check(a, shape, x, cap));
        }
    }
}

pub const net = @import("tag_net.zig");
const DeviceGates = struct {
    b: *net.Builder,
    l: Layout,
    zero: usize,
    addresses: []const usize,
    index: usize = 0,

    /// Rows are ordered by the sentinel flag, key and original position.
    /// All fields of a short sort reuse the same address wires.
    pub fn sort(d: *DeviceGates, rows: [][]usize, _: void) !void {
        const b = d.b;
        const s = d.l.shape;
        const n = rows.len;
        const g: usize = s.tag.height;
        const w = s.tag.width;
        const addr = try b.a.alloc(usize, n * g);
        for (d.addresses[d.index..][0..n], 0..) |a, i| {
            for (0..g) |k| addr[i * g + k] = try b.fresh(@truncate(a >> @intCast(g - 1 - k)));
        }
        d.index += n;
        const data = try b.a.alloc(usize, n * w);
        for (0..d.l.fields) |f| {
            @memset(data, d.zero);
            for (rows, 0..) |row, i| {
                const start = f * g;
                const len = @min(row.len - start, g);
                @memcpy(data[i * w + (w - g) ..][0..len], row[start..][0..len]);
            }
            const out = try b.tag(s.tag, data, addr);
            for (rows, 0..) |row, i| {
                const start = f * g;
                const len = @min(row.len - start, g);
                const chunk = out[i * w ..][0..w];
                @memcpy(row[start..][0..len], chunk[w - g ..][0..len]);
                for (chunk[0 .. w - g]) |id| try b.fix(id, 0);
                for (chunk[w - g + len ..]) |id| try b.fix(id, 0);
            }
        }
        const end = 1 + s.key + d.l.index_bits;
        for (1..n) |i| try b.fix(try b.lt(rows[i - 1][0..end], rows[i][0..end], d.zero), 1);
    }
};

/// Insert the sort between arbitrary input wires and downstream logic.
/// Only the witness values depend on the proposed address array.
pub fn circuit(b: *net.Builder, s: Shape, input: []const usize, addresses: []const usize) ![]const usize {
    const l = try s.layout();
    if (input.len != l.io_bits or addresses.len != l.guesses) return error.InvalidShape;
    if (try l.incidences() > b.cap.incidences - b.cost) return error.CircuitLimit;
    for (addresses) |j| if (j >= l.plan.base) return error.InvalidAddress;
    const zero = try b.constant(0);
    const one = try b.constant(1);
    const constant = [_]usize{ zero, one };
    const rows = try b.a.alloc([]usize, l.plan.padded);
    for (rows, 0..) |*r, i| {
        const real = i < s.count;
        const row = try b.a.alloc(usize, l.stride);
        @memset(row, zero);
        row[0] = if (real) zero else one;
        for (0..l.index_bits) |j| row[1 + s.key + j] = constant[(i >> @intCast(l.index_bits - 1 - j)) & 1];
        if (real) {
            const src = input[i * l.raw ..][0..l.raw];
            @memcpy(row[1..][0..s.key], src[0..s.key]);
            @memcpy(row[1 + s.key + l.index_bits ..], src[s.key..]);
        }
        r.* = row;
    }
    var device = DeviceGates{ .b = b, .l = l, .zero = zero, .addresses = addresses };
    try l.plan.visit([]usize, b.a, rows, {}, &device);
    if (device.index != addresses.len) return error.InvalidLayout;
    const output = try b.a.alloc(usize, l.io_bits);
    for (rows, 0..) |row, i| {
        try b.fix(row[0], @intFromBool(i >= s.count));
        if (i >= s.count) continue;
        const dst = output[i * l.raw ..][0..l.raw];
        @memcpy(dst[0..s.key], row[1..][0..s.key]);
        @memcpy(dst[s.key..], row[1 + s.key + l.index_bits ..]);
    }
    return output;
}

/// The pins are all real inputs followed by all real outputs in row
/// order. No row containing a sentinel is exposed. Core gates have at
/// most three binary arguments, and every tag is nonswitchable.
pub fn compile(a: A, s: Shape, input: []const u1, q: Trace, cap: net.Budget) !net.Net {
    try q.check(a, s, input, cap.incidences);
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    var b = net.Builder{ .a = arena.allocator(), .cap = cap };
    const src = try b.a.alloc(usize, input.len);
    for (src, input) |*i, v| i.* = try b.open(v);
    const dst = try circuit(&b, s, src, q.addresses);
    for (dst, q.output) |i, v| {
        if (b.value(i) != v) return error.InvalidOutput;
        try b.expose(i);
    }
    const r = b.close(arena);
    if (r.incidences != try q.layout.incidences() or r.block.calls.len != q.layout.calls) return error.InvalidAccounting;
    if (try r.weight(a, r.path) != 1) return error.InvalidAssignment;
    return r;
}

test "compile a lifted stable sort to fixed trivalent gates with nonswitchable calls" {
    const a = t.allocator;
    const s = Shape{ .tag = .{ .height = 4, .width = 6 }, .count = 17, .key = 1, .payload = 2 };
    const l = try s.layout();
    var x: [51]u1 = undefined;
    for (&x, 0..) |*v, i| v.* = @truncate(i * 7 + i / 3 + i / 5);
    const cap = net.Budget{ .gates = 500000, .wires = 1000000, .incidences = try l.incidences() };
    var q = try Trace.issue(a, s, &x, cap.incidences);
    defer q.deinit();
    var n = try compile(a, s, &x, q, cap);
    defer n.deinit();
    const pins = try n.pins(a);
    defer a.free(pins);
    try t.expectEqualSlices(u1, &x, pins[0..x.len]);
    try t.expectEqualSlices(u1, q.output, pins[x.len..]);
    try t.expectEqual(l.calls, n.block.calls.len);
    const hijacked = n.block.calls[0].addresses[2];
    n.path[hijacked] ^= 1;
    try t.expectEqual(0, try n.weight(a, n.path));
    n.path[hijacked] ^= 1;
    var changed = cap;
    changed.wires = n.path.len - 1;
    try t.expectError(error.WireLimit, compile(a, s, &x, q, changed));
    changed = cap;
    changed.gates = n.block.hardware.gates.len - 1;
    try t.expectError(error.GateLimit, compile(a, s, &x, q, changed));
    @memset(&x, 0);
    var other = try Trace.issue(a, s, &x, cap.incidences);
    defer other.deinit();
    var z = try compile(a, s, &x, other, cap);
    defer z.deinit();
    try t.expectEqualSlices(@import("program.zig").Gate, n.block.hardware.gates, z.block.hardware.gates);
    for (n.block.calls, z.block.calls) |c, d| {
        try t.expectEqualSlices(usize, c.input, d.input);
        try t.expectEqualSlices(usize, c.output, d.output);
        try t.expectEqualSlices(usize, c.addresses, d.addresses);
    }
    // The witness for the second input also fits the first hardware.
    try t.expectEqual(1, try n.weight(a, z.path));
}
