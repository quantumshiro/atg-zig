//! Exact number of nonswitchable calls for the delayed LSD passes in §13.
//! The small executable instances may use an extra, padded bottom sort.
//! The sufficient hypotheses of Radix.Plan rule this out in the uniform bound.
const std = @import("std");
const math = std.math;
const t = std.testing;
const column = @import("columnsort.zig");
const Tag = @import("routing.zig").Tag;

fn add(x: usize, y: usize) !usize {
    return math.add(usize, x, y);
}

fn mul(x: usize, y: usize) !usize {
    return math.mul(usize, x, y);
}

pub const Pass = struct {
    blocks: usize,
    packets: usize,
    next: usize,
    network: column.Plan,
    /// Largest packet including the position within this pass and the
    /// padding marker carried through the lifting permutations.
    bits: usize,
    local_calls: usize,
    lifted_calls: usize,
};

pub const Shape = struct {
    /// Count includes initialization and any prescribed canonical padding.
    count: usize,
    /// Records contain a big-endian unsigned key followed by a payload.
    key: usize,
    payload: usize,
    pack: usize,
    tag: Tag,

    pub fn layout(s: Shape) !Layout {
        const base = try s.tag.len();
        if (s.count == 0 or s.key == 0 or !math.isPowerOfTwo(s.pack) or s.tag.height < 4) return error.InvalidShape;
        const half = base / 2;
        const digit: usize = s.tag.height / 3;
        const radix: usize = @as(usize, 1) << @intCast(digit);
        const passes = try math.divCeil(usize, s.key, digit);
        const raw = try add(s.key, s.payload);
        const fields = try mul(try add(raw, 1), s.pack);
        const per = try add(try math.divCeil(usize, half, s.pack), radix + 1);
        const aligned = try mul(per, s.pack);
        if (aligned > base) return error.BlockTooLarge;
        if (fields > s.tag.width) return error.WordTooSmall;
        var r = Layout{
            .shape = s,
            .base = base,
            .half = half,
            .digit = digit,
            .radix = radix,
            .passes = passes,
            .raw = raw,
            .io_bits = try mul(raw, s.count),
            .packet = fields,
            .per_block = per,
            .aligned = aligned,
            .final = s.count,
        };
        for (0..passes) |_| {
            const row = try r.pass(r.final);
            r.local_calls = try add(r.local_calls, row.local_calls);
            r.lifted_calls = try add(r.lifted_calls, row.lifted_calls);
            r.max_width = @max(r.max_width, row.bits);
            r.final = row.next;
        }
        r.slots = try mul(base, try add(r.local_calls, r.lifted_calls));
        r.volume = try mul(r.slots, s.tag.width);
        r.address_bits = try mul(r.slots, s.tag.height);
        r.incidences = try add(try mul(2, r.volume), r.address_bits);
        return r;
    }
};

pub const Layout = struct {
    shape: Shape,
    base: usize,
    half: usize,
    digit: usize,
    radix: usize,
    passes: usize,
    raw: usize,
    io_bits: usize,
    packet: usize,
    per_block: usize,
    aligned: usize,
    final: usize,
    local_calls: usize = 0,
    lifted_calls: usize = 0,
    max_width: usize = 0,
    slots: usize = 0,
    volume: usize = 0,
    address_bits: usize = 0,
    incidences: usize = 0,

    pub fn validate(r: Layout) !void {
        if (!std.meta.eql(r, try r.shape.layout())) return error.InvalidLayout;
    }

    /// The public length sequence is independent of every key and payload.
    pub fn pass(r: Layout, previous: usize) !Pass {
        if (previous == 0 or r.half == 0) return error.InvalidShape;
        const blocks = try math.divCeil(usize, previous, r.half);
        const packets = try mul(blocks, r.per_block);
        const network = try column.Plan.init(@max(r.base, packets), r.base);
        try network.verify();
        const bits = try add(r.packet, 1 + @as(usize, math.log2_int(usize, network.padded)));
        if (bits > r.shape.tag.width) return error.WordTooSmall;
        return .{
            .blocks = blocks,
            .packets = packets,
            .network = network,
            .bits = bits,
            .next = try mul(packets, r.shape.pack),
            .local_calls = try mul(2, blocks),
            .lifted_calls = math.cast(usize, network.stats.calls) orelse return error.Overflow,
        };
    }

    /// Exact hypotheses of TagRoute.Radix.Plan for the best integral
    /// exponent a with 2*n ≤ (2^height)^a. All calculations are integral.
    pub fn uniform(r: Layout) !bool {
        try r.validate();
        const n: u128 = r.shape.count;
        const b: u128 = r.shape.pack;
        const q: u128 = r.half;
        const j: u128 = r.passes;
        const a = try math.divCeil(u128, math.log2_int_ceil(u128, 2 * n), r.shape.tag.height);
        if (6 * j * ((r.radix + 2) * b) > q or 2 * j * q > n or
            @as(u128, r.base) * b > n or 8 * math.pow(u128, a, 8) > b) return false;
        if (r.final > 2 * n or r.slots > 14 * j * n) return error.InvalidBound;
        return true;
    }
};

test "two local calls on every block, fixed packet extent and exact bottom cost" {
    const s = Shape{ .count = 43, .key = 5, .payload = 4, .pack = 2, .tag = .{ .height = 6, .width = 32 } };
    const r = try s.layout();
    try r.validate();
    try t.expect(!try r.uniform());
    try t.expectEqual(3, r.passes);
    try t.expectEqual(42, r.aligned);
    const a = try r.pass(43);
    const b = try r.pass(a.next);
    const c = try r.pass(b.next);
    try t.expectEqual(84, a.next);
    try t.expectEqual(126, b.next);
    try t.expectEqual(168, c.next);
    try t.expectEqual(c.next, r.final);
    try t.expectEqual(18, r.local_calls);
    try t.expectEqual(2 + c.lifted_calls, r.lifted_calls);
    try t.expectEqual((18 + r.lifted_calls) * 64 * 32, r.volume);
    try t.expectEqual((18 + r.lifted_calls) * 64 * 70, r.incidences);
    var bad = r;
    bad.local_calls -= 1;
    try t.expectError(error.InvalidLayout, bad.validate());
}

test "uniform cost holds at large virtual sizes without allocating a slot" {
    if (@bitSizeOf(usize) < 64) return error.SkipZigTest;
    const s = Shape{ .count = @as(usize, 1) << 35, .key = 15, .payload = 2, .pack = 2048, .tag = .{ .height = 24, .width = 37000 } };
    const r = try s.layout();
    try t.expect(try r.uniform());
    try t.expect(r.slots <= 14 * r.passes * s.count);
}

test "check sizes before allocating the delayed lists" {
    var s = Shape{ .count = 4, .key = 1, .payload = 3, .pack = 3, .tag = .{ .height = 4, .width = 128 } };
    try t.expectError(error.InvalidShape, s.layout());
    s.pack = 4;
    try t.expectError(error.BlockTooLarge, s.layout());
    s.pack = 2;
    s.tag.width = 14;
    try t.expectError(error.WordTooSmall, s.layout());
    s.tag.width = 15;
    _ = try s.layout();
    s.payload = math.maxInt(usize);
    try t.expectError(error.Overflow, s.layout());
}
