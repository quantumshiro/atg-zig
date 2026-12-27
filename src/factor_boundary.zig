//! A cut remains a shared message across all later substitutions.
//! Both of its ends travel with the open arguments of the graph. Its
//! padded bits belong only to the message and have canonical value zero.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const graph = @import("factor_graph.zig");
const reports = @import("shrink_reports.zig");

pub const Field = struct {
    /// Position numbers in the current value graph.
    from: usize,
    to: usize,
    width: usize,
};
pub const Packet = struct {
    fields: []const Field,
    shift: usize = 0,
    padding: ?usize = null,
};
pub const Limits = struct {
    groups: usize = 1 << 20,
    fields: usize = 1 << 22,
    bits: usize = 1 << 24,
};
pub const Address = struct {
    packet: usize,
    lane: usize,
    offset: usize,
    width: usize,
    receive: bool,
    /// Index in the padded cut message, after all preceding packets.
    bit: usize,
};

pub const Boundary = struct {
    pins: usize,
    packets: []const Packet = &.{},
    /// Active and padded widths. The two ends occupy 2*active logical
    /// arguments after the true open bits.
    active: usize = 0,
    traffic: usize = 0,
    fields: usize = 0,

    pub fn init(pins: usize, packets: []const Packet, limit: Limits) !Boundary {
        if (packets.len > limit.groups) return error.GroupLimit;
        var b = Boundary{ .pins = pins, .packets = packets };
        for (packets) |q| {
            if (!math.isPowerOfTwo(q.fields.len) or q.shift >= q.fields.len) return error.InvalidShift;
            if (q.fields.len > limit.fields - b.fields) return error.FieldLimit;
            b.fields += q.fields.len;
            for (q.fields) |f| {
                const k = q.padding orelse f.width;
                if (k < f.width) return error.PaddingTooShort;
                if (k > limit.bits - b.traffic) return error.TrafficLimit;
                b.traffic += k;
                b.active += f.width;
            }
        }
        _ = try b.arguments();
        return b;
    }

    pub fn arguments(b: Boundary) !usize {
        return math.add(usize, b.pins, try math.mul(usize, b.active, 2));
    }
    pub fn check(b: Boundary) !void {
        const q = try init(b.pins, b.packets, .{ .groups = b.packets.len, .fields = b.fields, .bits = b.traffic });
        if (q.active != b.active or q.traffic != b.traffic or q.fields != b.fields) return error.InvalidBoundary;
    }

    pub fn validate(b: Boundary, a: A, g: graph.View) !void {
        try b.check();
        if (try b.arguments() != g.open) return error.PinMismatch;
        if (b.packets.len == 0) return;
        const owner = try a.alloc(usize, g.open);
        defer a.free(owner);
        @memset(owner, g.sites.len);
        for (g.sites, 0..) |s, pos| for (s.open) |id| {
            if (id >= g.open or owner[id] != g.sites.len) return error.InvalidPin;
            owner[id] = pos;
        };
        for (owner) |pos| if (pos == g.sites.len) return error.InvalidPin;
        var first = b.pins;
        for (b.packets) |q| for (q.fields) |f| {
            for ([_]usize{ f.from, f.to }) |pos| {
                if (pos >= g.sites.len) return error.InvalidPosition;
                for (owner[first..][0..f.width]) |actual| if (actual != pos) return error.WrongOwner;
                first += f.width;
            }
        };
    }

    /// Number both endpoint argument slices in field order. Keep the
    /// receiver lane in its own coordinates, before the inverse XOR.
    pub fn addresses(b: Boundary, a: A) ![]Address {
        try b.check();
        const out = try a.alloc(Address, 2 * b.active);
        var bit: usize = 0;
        var first: usize = 0;
        for (b.packets, 0..) |q, i| for (q.fields, 0..) |f, j| {
            for ([_]bool{ false, true }) |receive| {
                for (out[first..][0..f.width], 0..) |*dst, k| {
                    dst.* = .{ .packet = i, .lane = if (receive) j ^ q.shift else j, .offset = k, .width = f.width, .receive = receive, .bit = bit + k };
                }
                first += f.width;
            }
            bit += q.padding orelse f.width;
        };
        return out;
    }

    pub fn expand(b: Boundary, open: []const u1, cuts: []const u1, out: []u1) !void {
        try b.check();
        if (open.len != b.pins or cuts.len != b.traffic or out.len != try b.arguments()) return error.InvalidShape;
        var bit: usize = 0;
        for (b.packets) |q| for (q.fields) |f| {
            const len = q.padding orelse f.width;
            for (cuts[bit + f.width .. bit + len]) |u| if (u != 0) return error.InvalidPadding;
            bit += len;
        };
        @memcpy(out[0..open.len], open);
        var offset = open.len;
        bit = 0;
        for (b.packets) |q| for (q.fields) |f| {
            for (0..2) |_| {
                @memcpy(out[offset..][0..f.width], cuts[bit..][0..f.width]);
                offset += f.width;
            }
            bit += q.padding orelse f.width;
        };
    }

    /// Decode only after checking both copies, including on self-loops.
    pub fn extract(b: Boundary, input: []const u1, open: []u1, cuts: []u1) !void {
        try b.check();
        if (open.len != b.pins or cuts.len != b.traffic or input.len != try b.arguments()) return error.InvalidShape;
        var offset = open.len;
        for (b.packets) |q| for (q.fields) |f| {
            if (!std.mem.eql(u1, input[offset..][0..f.width], input[offset + f.width ..][0..f.width])) return error.InconsistentCopy;
            offset += 2 * f.width;
        };
        @memcpy(open, input[0..open.len]);
        @memset(cuts, 0);
        offset = open.len;
        var bit: usize = 0;
        for (b.packets) |q| for (q.fields) |f| {
            @memcpy(cuts[bit..][0..f.width], input[offset..][0..f.width]);
            offset += 2 * f.width;
            bit += q.padding orelse f.width;
        };
    }

    /// Use an arena. Move all inherited endpoints even when the
    /// corresponding field has width zero.
    pub fn move(b: Boundary, mem: A, host: []const usize, extra: []const Packet, limit: Limits) !Boundary {
        try b.check();
        if (b.packets.len > limit.groups or extra.len > limit.groups - b.packets.len) return error.GroupLimit;
        const packets = try mem.alloc(Packet, b.packets.len + extra.len);
        for (b.packets, packets[0..b.packets.len]) |q, *dst| {
            const fields = try mem.dupe(Field, q.fields);
            for (fields) |*f| {
                if (f.from >= host.len or f.to >= host.len) return error.InvalidPosition;
                f.from = host[f.from];
                f.to = host[f.to];
            }
            dst.* = .{ .shift = q.shift, .fields = fields, .padding = q.padding };
        }
        @memcpy(packets[b.packets.len..], extra);
        return init(b.pins, packets, limit);
    }

    /// Locations used by the six-point substitution, including D*.
    pub fn through(b: Boundary, mem: A, step: reports.Step, limit: Limits) !Boundary {
        if (b.packets.len == 0) return init(b.pins, &.{}, limit);
        const p = step.input.packing;
        const lanes = p.shape.lanes();
        const host = try mem.alloc(usize, try math.mul(usize, lanes, step.input.layout.bases));
        defer mem.free(host);
        for (host, 0..) |*dst, i| {
            const loc = try p.image(.{ .base = i / lanes, .lane = i % lanes }, step.decision.placement);
            dst.* = loc.base * p.shape.residual + loc.lane;
        }
        return b.move(mem, host, &.{}, limit);
    }
};

const t = std.testing;
const terminal = @import("factor_tasks.zig");

test "a translated cut shares bits with its two former ends and forces zero padding" {
    const a = t.allocator;
    const truth = @import("task_truth.zig");
    const limits = (graph.Limits{}).lookup;
    var one = try truth.compile(a, 0, &.{1}, limits);
    defer one.deinit();
    var u = try truth.compile(a, 3, &.{ 1, 0, 0, 1, -1, 0, 0, -1 }, limits);
    defer u.deinit();
    var v = try truth.compile(a, 2, &.{ 1, 0, 0, 1 }, limits);
    defer v.deinit();
    var store = try graph.Store.init(a);
    defer store.deinit();
    // The true pin and the first selected cut bit arrive at the first
    // site. An active edge joins the same two sites independently.
    const sites = [_]graph.Site{ .{ .open = &.{ 0, 1 }, .recipe = 1 }, .{ .open = &.{}, .recipe = 0 }, .{ .open = &.{}, .recipe = 0 }, .{ .open = &.{2}, .recipe = 2 } };
    const g = try graph.assemble(store.mem(), 2, 2, 1, &sites, &.{ one.prepared, u.prepared, v.prepared }, &.{
        .{ .arc = 0, .from = 0, .to = 3, .width = 1 },
    }, .{});
    const ends = [_]Field{ .{ .from = 0, .to = 3, .width = 1 }, .{ .from = 1, .to = 2, .width = 0 } };
    const b = try Boundary.init(1, &.{.{ .fields = &ends, .shift = 1, .padding = 2 }}, .{});
    try b.validate(a, g);
    var old: [3]u1 = undefined;
    try b.expand(&.{1}, &.{ 1, 0, 0, 0 }, &old);
    try t.expectEqualSlices(u1, &.{ 1, 1, 1 }, &old);
    try t.expectError(error.InvalidPadding, b.expand(&.{1}, &.{ 1, 0, 1, 0 }, &old));
    var open: [1]u1 = undefined;
    var cut: [4]u1 = undefined;
    try b.extract(&old, &open, &cut);
    try t.expectEqualSlices(u1, &.{ 1, 0, 0, 0 }, &cut);
    old[2] = 0;
    try t.expectError(error.InconsistentCopy, b.extract(&old, &open, &cut));
    var c = try terminal.compile(a, &.{.{ .view = g, .cuts = b }}, .{});
    defer c.deinit();
    const alt = c.terms[0];
    try t.expectEqual(1, c.pins);
    try t.expectEqual(5, alt.plan.report.traffic);
    try t.expectEqual(3, alt.plan.report.padding);
    try t.expectEqual(1, alt.layout.messages[1].shift);
    try t.expectEqual(@import("task_sum.zig").Role.cut, alt.block().roles.?[1]);
    var x = try c.contract(a, &.{1}, 1000);
    defer x.deinit();
    try t.expectEqual(2, x.paths);
    try t.expectEqual(-1, x.value.signum());
    try t.expectEqual(1, x.value.logFloor().?);
    var p = try c.program(a, 0, .{});
    defer p.deinit();
    const result = try p.contract(a, &.{1}, 1 << 20);
    try t.expectEqual(-2, result.value);
    try t.expectEqual(2, result.surviving);
    var reject = try p.run(a, &.{1}, &.{.{ .setting = 0, .shared = &.{ 1, 1, 0, 0, 1 } }});
    defer reject.deinit();
    try t.expectEqual(0, reject.sign());
    try t.expectError(error.SplitCut, terminal.compile(a, &.{.{ .view = g, .cuts = b, .assignment = &.{ 0, 1, 0, 1 } }}, .{}));
    const moved = try b.move(store.mem(), &.{ 1, 0, 2, 3 }, &.{}, .{});
    try t.expectError(error.WrongOwner, moved.validate(a, g));
}
