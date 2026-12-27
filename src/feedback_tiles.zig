//! §15 tiled memory verification. Crossing stages exchange entire
//! aligned tiles. Each tile checks the outgoing copy and computes its
//! own comparator outputs from one local and one received record.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
pub const Row = @import("routing.zig").Access;

fn less(x: Row, y: Row) bool {
    return x.address < y.address or (x.address == y.address and x.time < y.time);
}

pub const Layer = struct {
    group: usize,
    displacement: usize,

    pub fn partner(s: Layer, c: Grid, tile: usize) !usize {
        if (tile >= c.tiles or s.displacement >= c.rows) return error.InvalidIndex;
        return tile ^ (s.displacement / c.tile);
    }
};

pub const Exchange = struct {
    layer: usize,
    from: usize,
    to: usize,
    /// The message is records[offset..][0..tile], in lane order.
    offset: usize,
};

pub const Grid = struct {
    rows: usize,
    tile: usize,
    tiles: usize,
    layers: usize,
    crossing: usize,
    traffic: usize,

    pub fn init(rows: usize, tile: usize) !Grid {
        if (tile == 0 or rows < tile or !math.isPowerOfTwo(rows) or !math.isPowerOfTwo(tile))
            return error.InvalidShape;
        const n: usize = math.log2_int(usize, rows);
        const b: usize = math.log2_int(usize, rows / tile);
        const crossing = b * (b + 1) / 2;
        return .{ .rows = rows, .tile = tile, .tiles = rows / tile, .layers = n * (n + 1) / 2, .crossing = crossing, .traffic = try math.mul(usize, rows, crossing) };
    }

    fn check(c: Grid) !void {
        if (!std.meta.eql(c, try Grid.init(c.rows, c.tile))) return error.InvalidGrid;
    }

    pub fn stage(c: Grid, index: usize) !Layer {
        if (index >= c.layers) return error.InvalidIndex;
        var j = index;
        var depth: usize = 1;
        while (j >= depth) : (depth += 1) j -= depth;
        if (depth >= @bitSizeOf(usize)) return error.InvalidGrid;
        return .{ .group = @as(usize, 1) << @intCast(depth), .displacement = @as(usize, 1) << @intCast(depth - j - 1) };
    }

    /// One sender and one receiver per tile in each crossing layer.
    pub fn messages(c: Grid, a: A) ![]Exchange {
        try c.check();
        const out = try a.alloc(Exchange, c.traffic / c.tile);
        errdefer a.free(out);
        var k: usize = 0;
        for (0..c.layers) |i| {
            const s = try c.stage(i);
            if (s.displacement < c.tile) continue;
            for (0..c.tiles) |u| {
                out[k] = .{ .layer = i, .from = u, .to = try s.partner(c, u), .offset = k * c.tile };
                k += 1;
            }
        }
        return out;
    }

    /// Trailing reads occupy the final rows. Split each dense range at
    /// tile boundaries. A control range contains exactly one bit.
    pub fn split(c: Grid, a: A, outputs: []const Range) ![]Piece {
        try c.check();
        var total: usize = 0;
        for (outputs) |v| {
            if (v.bits == 0 or (v.control and v.bits != 1)) return error.InvalidRange;
            total = try math.add(usize, total, v.bits);
            _ = try math.add(usize, v.offset, v.bits);
        }
        if (total > c.rows) return error.InvalidShape;
        var parts: std.ArrayList(Piece) = .empty;
        defer parts.deinit(a);
        var tick = c.rows - total;
        for (outputs, 0..) |v, i| {
            var pos: usize = 0;
            while (pos < v.bits) {
                const width = @min(c.tile - tick % c.tile, v.bits - pos);
                try parts.append(a, .{ .range = i, .tile = tick / c.tile, .row = tick % c.tile, .output = tick - (c.rows - total), .task = v.task, .offset = v.offset + pos, .bits = width });
                tick += width;
                pos += width;
            }
        }
        if (parts.items.len > @as(u128, outputs.len) + c.tiles - 1) return error.InvalidRange;
        return parts.toOwnedSlice(a);
    }
};

pub const Range = struct {
    task: usize,
    offset: usize,
    bits: usize,
    control: bool = false,
};

pub const Piece = struct {
    range: usize,
    tile: usize,
    row: usize,
    output: usize,
    task: usize,
    offset: usize,
    bits: usize,
};

fn exchange(s: Layer, i: usize, x: Row, y: Row) Row {
    const first = ((i & s.group) == 0) == ((i & s.displacement) == 0);
    return if (first == less(x, y)) x else y;
}

const Mode = union(enum) { write: []Row, read: []const Row };

/// With read mode, compare outgoing messages before consuming their
/// partners. Within a tile the corresponding two lanes are local.
fn sort(c: Grid, data: []Row, mode: Mode) !void {
    var base: usize = 0;
    for (0..c.layers) |i| {
        const s = try c.stage(i);
        if (s.displacement >= c.tile) {
            const tape: []const Row = switch (mode) {
                .write => |v| take: {
                    @memcpy(v[base..][0..c.rows], data);
                    break :take v[base..][0..c.rows];
                },
                .read => |v| v[base..][0..c.rows],
            };
            for (0..c.tiles) |u| {
                const to = try s.partner(c, u);
                for (0..c.tile) |j| {
                    const k = u * c.tile + j;
                    if (!std.meta.eql(data[k], tape[k])) return error.InvalidExchange;
                    data[k] = exchange(s, k, data[k], tape[to * c.tile + j]);
                }
            }
            base += c.rows;
        } else {
            for (data, 0..) |*x, j| {
                const k = j ^ s.displacement;
                if (k <= j) continue;
                if (less(x.*, data[k]) != (j & s.group == 0)) std.mem.swap(Row, x, &data[k]);
            }
        }
    }
    if (base != c.traffic) return error.InvalidGrid;
}

fn initial(c: Grid, capacity: usize, chronological: []const Row) !void {
    try c.check();
    if (capacity == 0 or chronological.len != c.rows) return error.InvalidShape;
    for (chronological, 0..) |v, i| {
        if (v.time != i or v.address >= capacity or (!v.write and v.before != v.after)) return error.InvalidAccess;
    }
}

fn adjacent(c: Grid, sorted: []const Row, borders: []const Row) !void {
    for (0..c.tiles) |u| {
        const block = sorted[u * c.tile ..][0..c.tile];
        if (u + 1 < c.tiles and !std.meta.eql(block[c.tile - 1], borders[u])) return error.InvalidBoundary;
        for (block, 0..) |v, i| {
            if (i == 0 and u == 0) {
                if (v.before != 0) return error.StaleRead;
                continue;
            }
            const x = if (i == 0) borders[u - 1] else block[i - 1];
            if (!less(x, v)) return error.InvalidOrder;
            const expected = if (x.address == v.address) x.after else 0;
            if (v.before != expected) return error.StaleRead;
        }
    }
}

pub const Tape = struct {
    allocator: A,
    /// Copies sent across tile boundaries at nonlocal XOR layers.
    records: []Row,
    /// Last record of each tile except the last in the sorted array.
    borders: []Row,

    pub fn deinit(v: *Tape) void {
        v.allocator.free(v.records);
        v.allocator.free(v.borders);
        v.* = undefined;
    }

    pub fn issue(a: A, c: Grid, capacity: usize, chronological: []const Row, max_traffic: usize) !Tape {
        try initial(c, capacity, chronological);
        if (c.traffic > max_traffic) return error.TrafficLimit;
        const values = try a.dupe(Row, chronological);
        defer a.free(values);
        const records = try a.alloc(Row, c.traffic);
        errdefer a.free(records);
        const borders = try a.alloc(Row, c.tiles - 1);
        errdefer a.free(borders);
        try sort(c, values, .{ .write = records });
        for (borders, 1..) |*x, u| x.* = values[u * c.tile - 1];
        try adjacent(c, values, borders);
        return .{ .allocator = a, .records = records, .borders = borders };
    }

    /// Recompute one worker's portion with no access to the other
    /// chronological rows. Its incoming records are the checked sends
    /// of the corresponding XOR partners and adjacent tile.
    pub fn local(v: Tape, a: A, c: Grid, capacity: usize, u: usize, block: []const Row) !void {
        try c.check();
        if (v.records.len != c.traffic or v.borders.len != c.tiles - 1 or u >= c.tiles or block.len != c.tile)
            return error.InvalidShape;
        const data = try a.dupe(Row, block);
        defer a.free(data);
        const start = u * c.tile;
        for (data, 0..) |r, i| {
            if (r.time != start + i or r.address >= capacity or (!r.write and r.before != r.after)) return error.InvalidAccess;
        }
        var base: usize = 0;
        for (0..c.layers) |k| {
            const s = try c.stage(k);
            if (s.displacement >= c.tile) {
                const from = try s.partner(c, u);
                for (data, 0..) |*r, i| {
                    if (!std.meta.eql(r.*, v.records[base + start + i])) return error.InvalidExchange;
                    r.* = exchange(s, start + i, r.*, v.records[base + from * c.tile + i]);
                }
                base += c.rows;
            } else {
                for (data, 0..) |*r, i| {
                    const j = i ^ s.displacement;
                    if (j <= i) continue;
                    if (less(r.*, data[j]) != ((start + i) & s.group == 0)) std.mem.swap(Row, r, &data[j]);
                }
            }
        }
        if (u + 1 < c.tiles and !std.meta.eql(v.borders[u], data[c.tile - 1])) return error.InvalidBoundary;
        for (data, 0..) |r, i| {
            if (i + u == 0) {
                if (r.before != 0) return error.StaleRead;
                continue;
            }
            const x = if (i == 0) v.borders[u - 1] else data[i - 1];
            if (!less(x, r)) return error.InvalidOrder;
            if (r.before != if (r.address == x.address) x.after else @as(u128, 0)) return error.StaleRead;
        }
    }

    pub fn verify(v: Tape, a: A, c: Grid, capacity: usize, chronological: []const Row) !void {
        try initial(c, capacity, chronological);
        if (v.records.len != c.traffic or v.borders.len != c.tiles - 1) return error.InvalidShape;
        const values = try a.dupe(Row, chronological);
        defer a.free(values);
        try sort(c, values, .{ .read = v.records });
        try adjacent(c, values, v.borders);
    }
};

test "every XOR sort exchange sends a whole ordered tile and every final border is checked" {
    const t = std.testing;
    const a = t.allocator;
    var data = [_]u128{0} ** 5;
    var rows: [32]Row = undefined;
    for (&rows, 0..) |*x, i| {
        const j = (3 * i + 1) % data.len;
        const next = if (i % 3 == 0) i + 1 else data[j];
        x.* = .{ .address = j, .time = i, .before = data[j], .after = next, .write = i % 3 == 0 };
        data[j] = next;
    }
    for ([_]usize{ 1, 2, 4, 8, 16, 32 }) |tile| {
        const c = try Grid.init(rows.len, tile);
        var z = try Tape.issue(a, c, data.len, &rows, 1000);
        defer z.deinit();
        try z.verify(a, c, data.len, &rows);
        for (0..c.tiles) |u| try z.local(a, c, data.len, u, rows[u * tile ..][0..tile]);
        const m = try c.messages(a);
        defer a.free(m);
        try t.expectEqual(z.records.len, m.len * tile);
        if (tile == 32) continue;
        for (m, 0..) |v, i| {
            try t.expectEqual(i * tile, v.offset);
            try t.expectEqual(v.from ^ ((try c.stage(v.layer)).displacement / tile), v.to);
        }
        z.records[z.records.len - 1].after ^= 1;
        try t.expectError(error.InvalidExchange, z.verify(a, c, data.len, &rows));
        z.records[z.records.len - 1].after ^= 1;
        z.borders[0].before ^= 1;
        try t.expectError(error.InvalidBoundary, z.verify(a, c, data.len, &rows));
    }
    const c = try Grid.init(32, 4);
    rows[0].before = 9;
    try t.expectError(error.StaleRead, Tape.issue(a, c, data.len, &rows, 1000));
    try t.expectError(error.TrafficLimit, Tape.issue(a, c, data.len, &rows, 1));
}

test "range and tile cuts coincide or split once at each boundary" {
    const t = std.testing;
    const a = t.allocator;
    const c = try Grid.init(16, 4);
    const ranges = [_]Range{ .{ .task = 3, .offset = 4, .bits = 7 }, .{ .task = 9, .offset = 7, .bits = 1, .control = true }, .{ .task = 6, .offset = 8, .bits = 2 } };
    const parts = try c.split(a, &ranges);
    defer a.free(parts);
    try t.expectEqual(5, parts.len);
    var next: usize = 0;
    for (parts) |p| {
        try t.expectEqual(next, p.output);
        try t.expectEqual(next + 6, p.tile * c.tile + p.row);
        try t.expect(p.row + p.bits <= 4);
        next += p.bits;
    }
    try t.expectEqual(10, next);
    try t.expectError(error.InvalidRange, c.split(a, &.{.{ .task = 1, .offset = 0, .bits = 2, .control = true }}));
}
