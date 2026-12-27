//! Public tile endpoints and binary encodings of their state, sort and
//! output messages. Every field has a fixed width before traces are read.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const tiles = @import("feedback_tiles.zig");
const trace = @import("feedback_trace.zig");
const pack = @import("feedback_packing.zig");

pub const Packet = struct {
    message: pack.Message,
    offset: usize,
    kind: union(enum) {
        /// First access in a sorted exchange.
        batch: usize,
        /// Left tile for processor and sorted-record boundaries.
        adjacent: usize,
        /// First bit in the side program's trailing reads.
        read: usize,
    },
};

pub const Transport = struct {
    allocator: A,
    grid: tiles.Grid,
    width: u8,
    packets: []Packet,
    bits: usize,
    output: usize,
    task_base: usize,

    pub fn deinit(u: *Transport) void {
        u.allocator.free(u.packets);
        u.* = undefined;
    }

    /// Four words and one control bit encode either a memory row
    /// (address, time, before, after, write) or a processor boundary.
    pub fn rowBits(width: u8) usize {
        return 4 * @as(usize, width) + 1;
    }

    pub fn init(a: A, s: trace.Shape, width: u8, task_base: usize, ranges: []const tiles.Range) !Transport {
        if (width == 0 or width > 128) return error.InvalidWidth;
        const g = s.grid;
        _ = try math.add(usize, task_base, g.tiles);
        const exchange = try g.messages(a);
        defer a.free(exchange);
        const parts = try g.split(a, ranges);
        defer a.free(parts);
        const n = try math.add(usize, parts.len, try math.add(usize, exchange.len, g.tiles - 1));
        const packets = try a.alloc(Packet, n);
        errdefer a.free(packets);
        const unit = rowBits(width);
        var offset: usize = 0;
        var k: usize = 0;
        for (parts) |p| {
            if (p.task >= task_base or p.output != offset) return error.InvalidRange;
            packets[k] = .{ .message = .{ .from = p.tile + task_base, .to = p.task, .bits = p.bits }, .offset = offset, .kind = .{ .read = p.output } };
            k += 1;
            offset = try math.add(usize, offset, p.bits);
        }
        if (s.readout > g.rows or offset != g.rows - s.readout) return error.InvalidOutput;
        const output = offset;
        for (0..g.tiles - 1) |i| {
            packets[k] = .{ .message = .{ .from = i + task_base, .to = i + task_base + 1, .bits = 2 * unit }, .offset = offset, .kind = .{ .adjacent = i } };
            k += 1;
            offset = try math.add(usize, offset, 2 * unit);
        }
        for (exchange) |x| {
            const size = try math.mul(usize, g.tile, unit);
            packets[k] = .{ .message = .{ .from = x.from + task_base, .to = x.to + task_base, .bits = size }, .offset = offset, .kind = .{ .batch = x.offset } };
            k += 1;
            offset = try math.add(usize, offset, size);
        }
        return .{ .allocator = a, .grid = g, .width = width, .packets = packets, .bits = offset, .output = output, .task_base = task_base };
    }

    /// Each tile reads and emits at most one vector in a crossing layer.
    pub fn localBound(u: Transport) !usize {
        const g = u.grid;
        const values = try math.mul(usize, g.tile, try math.add(usize, 2 * g.crossing, 2));
        return math.mul(usize, rowBits(u.width), try math.add(usize, values, 4));
    }

    fn serialize(u: Transport, r: trace.Trace, stream: *Stream) !void {
        const g = u.grid;
        if (!std.meta.eql(r.shape.grid, g) or r.output.len != u.output or r.borders.len != g.tiles - 1 or
            r.tape.borders.len != g.tiles - 1 or r.tape.records.len != g.traffic) return error.InvalidShape;
        for (u.packets) |p| {
            if (stream.position != p.offset) return error.InvalidPacket;
            switch (p.kind) {
                .read => |off| {
                    if (off > u.output or p.message.bits > u.output - off) return error.InvalidPacket;
                    for (r.output[off..][0..p.message.bits]) |x| try stream.bit(x);
                },
                .adjacent => |i| {
                    if (i >= r.borders.len) return error.InvalidPacket;
                    const st = r.borders[i];
                    try stream.word(st.pc);
                    try stream.word(st.acc);
                    try stream.word(st.accepted);
                    try stream.word(st.pointer);
                    try stream.bit(@intFromBool(st.negative));
                    try stream.row(r.tape.borders[i]);
                },
                .batch => |start| {
                    if (start > g.traffic or g.tile > g.traffic - start) return error.InvalidPacket;
                    for (r.tape.records[start..][0..g.tile]) |v| try stream.row(v);
                },
            }
            if (stream.position - p.offset != p.message.bits) return error.InvalidPacket;
        }
        if (stream.position != u.bits) return error.InvalidPacket;
    }

    pub fn write(u: Transport, r: trace.Trace, out: []u1) !void {
        if (out.len != u.bits) return error.InvalidShape;
        var stream = Stream{ .width = u.width, .buffer = .{ .send = out } };
        try u.serialize(r, &stream);
    }

    /// Check all sender bits and every remote read. Local processor
    /// and sorting checks use precisely these border and exchange arrays.
    pub fn check(u: Transport, r: trace.Trace, received: []const u1) !void {
        if (received.len != u.bits) return error.InvalidShape;
        var stream = Stream{ .width = u.width, .buffer = .{ .receive = received } };
        try u.serialize(r, &stream);
    }
};

const Stream = struct {
    width: u8,
    position: usize = 0,
    buffer: union(enum) { send: []u1, receive: []const u1 },

    fn bit(v: *Stream, x: u1) !void {
        switch (v.buffer) {
            .send => |out| {
                if (v.position >= out.len) return error.InvalidPacket;
                out[v.position] = x;
            },
            .receive => |in| if (v.position >= in.len or in[v.position] != x) return error.InvalidPacket,
        }
        v.position += 1;
    }
    fn word(v: *Stream, x: u128) !void {
        var k = x;
        for (0..v.width) |_| {
            try v.bit(@truncate(k));
            k >>= 1;
        }
        if (k != 0) return error.WordTooSmall;
    }
    fn row(v: *Stream, x: tiles.Row) !void {
        try v.word(x.address);
        try v.word(x.time);
        try v.word(x.before);
        try v.word(x.after);
        try v.bit(@intFromBool(x.write));
    }
};

test "binary exchange tape includes two neighboring checks and every trailing read" {
    const t = std.testing;
    const a = t.allocator;
    const d = trace.Device{ .machine = .{ .bits = 8, .steps = 1, .capacity = 3, .input = &.{ 1, 1, 0 }, .code = &.{.{ .op = .accept }} }, .mode = .side, .outputs = &.{ 0, 1, 2 } };
    const b = trace.Limits{ .tile = 2 };
    var r = try trace.Trace.issue(a, d, b, &.{0});
    defer r.deinit();
    try r.local(a, d, b, &.{0});
    var u = try Transport.init(a, r.shape, d.machine.bits, 2, &.{ .{ .task = 1, .offset = 3, .bits = 2 }, .{ .task = 0, .offset = 0, .bits = 1, .control = true } });
    defer u.deinit();
    try t.expectEqual(3, u.output);
    try t.expectEqual(1, u.packets[0].message.bits);
    try t.expectEqual(1, u.packets[1].message.bits);
    const data = try a.alloc(u1, u.bits);
    defer a.free(data);
    try u.write(r, data);
    try u.check(r, data);
    try t.expectEqualSlices(u1, r.output, data[0..3]);
    var loads = [_]usize{0} ** 10;
    for (u.packets) |p| {
        loads[p.message.from] += p.message.bits;
        loads[p.message.to] += p.message.bits;
    }
    for (loads[2..]) |load| try t.expect(load <= try u.localBound());
    data[data.len - 1] ^= 1;
    try t.expectError(error.InvalidPacket, u.check(r, data));
}
