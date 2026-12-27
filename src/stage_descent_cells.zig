//! One nonterminal height of Lemma 14.1. Physical slots are fixed
//! before any descriptor. The descriptor carries enabled counts.
//! The cut hardware checks those counts and routes complete calls.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const base = @import("descent.zig");
const compact = @import("compaction.zig");
const routing = @import("routing.zig");

/// W, C and d_b of the paper are budget, structural and merge.
/// Each old block has the same physical capacity. Rail counts include
/// all blocks merged into one cell, before merging the grid.
pub const Parameters = struct {
    tag: routing.Tag,
    blocks: usize,
    slots: usize,
    structural: usize,
    merge: usize,
    budget: u128,
    axes: usize,
    rails_per_axis: usize,
    catalyst_per_axis: usize,
    /// Use the least possible dyadic side unless supplied explicitly.
    side: ?usize = null,

    pub fn shape(p: Parameters) !Shape {
        if (p.blocks == 0 or p.slots == 0 or p.merge == 0 or p.axes == 0 or
            p.structural == 0 or p.rails_per_axis == 0 or p.catalyst_per_axis == 0 or
            !math.isPowerOfTwo(p.blocks) or !math.isPowerOfTwo(p.merge) or
            p.merge > p.blocks or p.merge / 16 < p.structural) return error.InvalidDimension;
        const r = p.blocks / p.merge;
        const R = try p.tag.volume();
        const physical = try math.mul(usize, p.blocks, p.slots);
        const E = try math.mul(usize, try math.mul(usize, r, p.axes), p.rails_per_axis);
        const lower = @as(u128, r) * R;
        if (p.budget < E or p.budget < lower) return error.VolumeTooSmall;
        if (@as(u128, physical) * R > @as(u256, p.structural) * p.budget)
            return error.PhysicalVolumeExceeded;
        const m = math.cast(usize, 1 + (p.budget - 1) / lower) orelse return error.Overflow;
        const count = try math.mul(usize, m, r);
        const requests = try math.mul(usize, m, p.catalyst_per_axis);
        const minimum = try math.add(usize, 2, (requests - 1) / p.rails_per_axis);
        const grid = base.Grid{ .axes = p.axes, .rails = p.rails_per_axis, .side = p.side orelse try math.ceilPowerOfTwo(usize, minimum), .requests = requests };
        const chunk = try grid.cells();
        if (chunk > r or r % chunk != 0) return error.IncompleteGrid;
        return .{
            .tag = p.tag,
            .cells = r,
            .parents = m,
            .total_parents = count,
            .inputs = physical / r,
            .physical = physical,
            .volume = @as(u128, count) * R,
            .rails = E,
            .grid = grid,
            .next_blocks = r / chunk,
        };
    }
};

pub const Shape = struct {
    tag: routing.Tag,
    cells: usize,
    parents: usize,
    total_parents: usize,
    inputs: usize,
    physical: usize,
    volume: u128,
    rails: usize,
    grid: base.Grid,
    next_blocks: usize,
};

/// A nonswitchable call is enabled even with the parent ports cut.
pub const State = enum {
    disabled,
    enabled,
    mandatory,
    pub fn on(s: State) bool {
        return s != .disabled;
    }
};

pub const Hardware = struct {
    params: Parameters,
    size: Shape,
    advice: compact.Advice,

    pub fn init(a: A, p: Parameters, limits: compact.Limits) !Hardware {
        const size = try p.shape();
        return .{ .params = p, .size = size, .advice = try compact.prepare(a, size.inputs, size.parents, limits) };
    }
    pub fn deinit(h: *Hardware) void {
        h.advice.deinit();
        h.* = undefined;
    }
    pub fn verify(h: Hardware, a: A) !void {
        try h.check();
        try h.advice.verify(a);
    }
    fn check(h: Hardware) !void {
        const g = h.advice.owned.graph;
        if (!std.meta.eql(try h.params.shape(), h.size) or
            g.inputs != h.size.inputs or g.outputs != h.size.parents) return error.InvalidShape;
    }

    pub fn assign(h: Hardware, a: A, counts: []const usize, calls: []const State) !Plan {
        try h.check();
        const p = h.params;
        const s = h.size;
        if (counts.len != p.blocks or calls.len != s.physical) return error.InvalidShape;
        const width = try p.tag.volume();
        var enabled: usize = 0;
        for (counts, 0..) |count, i| {
            const slots = calls[i * p.slots ..][0..p.slots];
            if (count != p.slots - std.mem.countScalar(State, slots, .disabled))
                return error.InvalidEnabledCount;
            enabled += count;
        }
        const load = @as(u128, enabled) * width;
        if (load > p.budget / 16) return error.EnabledVolumeExceeded;
        var allocation = try base.distribute(a, counts, s.cells);
        defer allocation.deinit();
        const blocks = try a.alloc(usize, p.blocks);
        errdefer a.free(blocks);
        const next = try a.alloc(usize, s.cells);
        defer a.free(next);
        @memset(next, 0);
        for (allocation.cell_for_block, 0..) |c, i| {
            if (next[c] >= p.merge) return error.InvalidAllocation;
            blocks[c * p.merge + next[c]] = i;
            next[c] += 1;
        }
        const parent = try a.alloc(?usize, s.physical);
        errdefer a.free(parent);
        const source = try a.alloc(?usize, s.total_parents);
        errdefer a.free(source);
        @memset(source, null);
        const active = try a.alloc(bool, s.inputs);
        defer a.free(active);
        var visits: u128 = 0;
        for (allocation.loads, 0..) |cell_load, c| {
            if (cell_load > s.parents / 8 or next[c] != p.merge) return error.InvalidAllocation;
            const group = blocks[c * p.merge ..][0..p.merge];
            for (active, 0..) |*bit, i| bit.* = calls[group[i / p.slots] * p.slots + i % p.slots].on();
            var matching = try h.advice.owned.graph.solve(a, active);
            defer matching.deinit();
            visits = try math.add(u128, visits, matching.work.edgeVisits());
            for (matching.output, 0..) |dest, i| {
                const id = group[i / p.slots] * p.slots + i % p.slots;
                parent[id] = null;
                if (dest) |d| {
                    const j = c * s.parents + d;
                    if (source[j] != null) return error.InvalidAllocation;
                    source[j] = id;
                    parent[id] = j;
                }
            }
        }
        return .{
            .allocator = a,
            .shape = s,
            .blocks = blocks,
            .parent = parent,
            .source = source,
            .enabled_volume = load,
            .edge_visits = visits,
        };
    }
};

pub const Plan = struct {
    allocator: A,
    shape: Shape,
    /// Old block labels in successive cell slots.
    blocks: []usize,
    /// Partial inverse maps on physical slots and parent slots.
    parent: []?usize,
    source: []?usize,
    enabled_volume: u128,
    edge_visits: u128,

    pub fn deinit(p: *Plan) void {
        p.allocator.free(p.blocks);
        p.allocator.free(p.parent);
        p.allocator.free(p.source);
        p.* = undefined;
    }

    /// Replay the deterministic switch program against the same advice.
    pub fn verify(p: Plan, a: A, h: Hardware, counts: []const usize, calls: []const State) !void {
        try h.verify(a);
        var q = try h.assign(a, counts, calls);
        defer q.deinit();
        if (!std.meta.eql(p.shape, q.shape) or p.enabled_volume != q.enabled_volume or p.edge_visits != q.edge_visits or
            !std.mem.eql(usize, p.blocks, q.blocks) or !std.mem.eql(?usize, p.parent, q.parent) or
            !std.mem.eql(?usize, p.source, q.source)) return error.InvalidAllocation;
    }

    /// A parent is passed as a whole. Active records may be inconsistent
    /// while the parent is cut. Disabled inputs must already be canonical.
    pub fn route(p: Plan, a: A, tag: routing.Tag, words: []const Record) !Parents {
        if (!std.meta.eql(tag, p.shape.tag) or p.parent.len != words.len or words.len != p.shape.physical or
            p.source.len != p.shape.total_parents) return error.InvalidShape;
        for (p.parent, words, 0..) |id, r, k| {
            try r.check(tag);
            if (id) |i| {
                if (i >= p.source.len or p.source[i] != k) return error.InvalidAllocation;
            } else if (!try tag.acceptsBits(a, r.inputs, r.outputs, r.tags, false)) return error.NonCanonical;
        }
        const stride = try math.add(usize, try math.mul(usize, 2, try tag.volume()), try math.mul(usize, try tag.len(), tag.height));
        const bits = try a.alloc(u1, try math.mul(usize, p.source.len, stride));
        errdefer a.free(bits);
        const out = Parents{ .allocator = a, .bits = bits, .tag = tag, .stride = stride };
        const R = try tag.volume();
        const g = tag.height;
        @memset(bits, 0);
        for (p.source, 0..) |slot, i| {
            const storage = bits[i * stride ..][0..stride];
            if (slot) |k| {
                if (k >= p.parent.len or p.parent[k] != i) return error.InvalidAllocation;
                const r = words[k];
                @memcpy(storage[0..R], r.inputs);
                @memcpy(storage[R..][0..R], r.outputs);
                @memcpy(storage[2 * R ..], r.tags);
            } else {
                for (0..try tag.len()) |j| for (0..g) |d| {
                    storage[2 * R + j * g + d] = @truncate(j >> @intCast(g - d - 1));
                };
            }
        }
        return out;
    }
};

pub const Record = struct {
    inputs: []const u1,
    outputs: []const u1,
    tags: []const u1,

    fn check(r: Record, tag: routing.Tag) !void {
        const R = try tag.volume();
        if (r.inputs.len != R or r.outputs.len != R or
            r.tags.len != try math.mul(usize, try tag.len(), tag.height)) return error.InvalidShape;
    }
};

pub const Parents = struct {
    allocator: A,
    bits: []u1,
    tag: routing.Tag,
    stride: usize,

    pub fn deinit(p: *Parents) void {
        p.allocator.free(p.bits);
        p.* = undefined;
    }
    pub fn record(p: Parents, i: usize) !Record {
        const R = try p.tag.volume();
        const n = try math.mul(usize, try p.tag.len(), p.tag.height);
        if (p.stride != try math.add(usize, try math.mul(usize, 2, R), n) or
            p.bits.len % p.stride != 0 or i >= p.bits.len / p.stride) return error.InvalidShape;
        const slice = p.bits[i * p.stride ..][0..p.stride];
        return .{ .inputs = slice[0..R], .outputs = slice[R..][0..R], .tags = slice[2 * R ..] };
    }

    pub fn exact(p: Parents, a: A) !bool {
        if (p.stride == 0 or p.bits.len == 0 or p.bits.len % p.stride != 0) return error.InvalidShape;
        for (0..p.bits.len / p.stride) |i| {
            const r = try p.record(i);
            if (!try p.tag.acceptsBits(a, r.inputs, r.outputs, r.tags, true)) return false;
        }
        return true;
    }
};

const sample = Parameters{
    .tag = .{ .height = 1, .width = 1 },
    .blocks = 64,
    .slots = 1,
    .structural = 2,
    .merge = 32,
    .budget = 64,
    .axes = 1,
    .rails_per_axis = 16,
    .catalyst_per_axis = 1,
};

test "counts survive cuts, compacted records carry whole tags, inactive extension is unique" {
    const t = std.testing;
    const a = t.allocator;
    var h = try Hardware.init(a, sample, .{});
    defer h.deinit();
    try t.expectEqual(16, h.size.parents);
    try t.expectEqual(32, h.size.inputs);
    var flags: [64]State = @splat(.disabled);
    flags[1] = .mandatory;
    flags[2] = .enabled;
    var counts: [64]usize = @splat(0);
    counts[1] = 1;
    try t.expectError(error.InvalidEnabledCount, h.assign(a, &counts, &flags));
    counts[2] = 1;
    var p = try h.assign(a, &counts, &flags);
    defer p.deinit();
    try p.verify(a, h, &counts, &flags);
    try t.expect(p.parent[1].? / 16 != p.parent[2].? / 16);
    const rest = Record{ .inputs = &.{ 0, 0 }, .outputs = &.{ 0, 0 }, .tags = &.{ 0, 1 } };
    const swap = Record{ .inputs = &.{ 1, 0 }, .outputs = &.{ 0, 1 }, .tags = &.{ 1, 0 } };
    var words: [64]Record = @splat(rest);
    words[1] = swap;
    var v = try p.route(a, sample.tag, &words);
    defer v.deinit();
    try t.expect(try v.exact(a));
    try t.expectEqualSlices(u1, swap.tags, (try v.record(p.parent[1].?)).tags);
    words[1].outputs = &.{ 0, 0 };
    var cut = try p.route(a, sample.tag, &words);
    defer cut.deinit();
    try t.expect(!try cut.exact(a));
    words[0] = swap;
    try t.expectError(error.NonCanonical, p.route(a, sample.tag, &words));
    p.parent[1] = null;
    try t.expectError(error.InvalidAllocation, p.verify(a, h, &counts, &flags));
    counts[3] = 1;
    flags[3] = .enabled;
    try t.expectError(error.EnabledVolumeExceeded, h.assign(a, &counts, &flags));
}

test "volumes and grid divisibility fail independently" {
    const t = std.testing;
    var p = sample;
    p.slots = 2;
    try t.expectError(error.PhysicalVolumeExceeded, p.shape());
    p = sample;
    p.budget = 63;
    try t.expectError(error.PhysicalVolumeExceeded, p.shape());
    p = sample;
    p.side = 4;
    try t.expectError(error.IncompleteGrid, p.shape());
}
