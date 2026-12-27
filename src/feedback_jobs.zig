//! Public assignment of the main and side tasks to the original factors.
//! Jobs are balanced before moving surplus rail intervals. Every moved
//! interval contributes one checked message with both of its ends.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const balance = @import("feedback_balance.zig");
const pack = @import("feedback_packing.zig");
const router = @import("feedback_router.zig");
const sc = @import("feedback_concentrator.zig");

fn add(x: usize, y: usize) !usize {
    return math.add(usize, x, y);
}
fn mul(x: usize, y: usize) !usize {
    return math.mul(usize, x, y);
}

pub const Task = struct {
    work: usize,
    /// Header excluding the per-port charges. Each header costs ≥ 1.
    header: usize = 1,
};

pub const Jobs = struct {
    tasks: []const Task,
    /// One task per rail interval, axis first, then original interval.
    owners: []const usize,
    /// Before assignment, endpoints are task indices.
    messages: []const pack.Message,
};

pub const Layout = struct {
    axes: usize,
    /// Rails per direction per factor.
    p: usize,
    /// U₀ intervals per bundle.
    intervals: usize,
    channels: pack.Parameters,

    pub fn shape(l: Layout) !Shape {
        if (l.axes == 0 or l.p == 0) return error.InvalidDimension;
        const c = l.channels;
        _ = try c.size();
        const H = try mul(l.intervals, c.quantum);
        if (H == 0 or l.p % H != 0 or c.per_factor % H != 0) return error.IncompleteBundle;
        const wire = router.Layout{ .factors = c.factors, .bundles = l.p / H, .intervals = l.intervals, .quantum = c.quantum };
        const tape = router.Layout{ .factors = c.factors, .bundles = c.per_factor / H, .intervals = l.intervals, .quantum = c.quantum };
        _ = try tape.shape();
        const s = try wire.shape();
        return .{ .rails = try mul(l.axes, s.bits), .per_axis = s.intervals, .intervals = try mul(l.axes, s.intervals), .dimensions = try add(l.axes, 3), .wire = wire, .tape = tape };
    }
};

pub const Shape = struct {
    rails: usize,
    per_axis: usize,
    intervals: usize,
    dimensions: usize,
    wire: router.Layout,
    tape: router.Layout,
};

pub const Limits = struct {
    denominator: usize = 16,
    port_bits: usize = 1,
    task_bound: usize = math.maxInt(usize),
    work: usize = math.maxInt(usize),
    auxiliary: usize = math.maxInt(usize),
    additive: ?usize = null,
    /// Check the paper's finite inequalities including 16λ = T p_w.
    strict: bool = false,
};

pub const Factor = struct {
    work: usize,
    description: usize,
    moved: usize = 0,
    ports: usize = 0,
};

pub const Move = struct { interval: usize, link: usize };

pub const Plan = struct {
    allocator: A,
    layout: Layout,
    table: []usize,
    assignment: balance.Assignment,
    /// Corrected owners of whole intervals. The task stays put.
    rails: []usize,
    moves: []Move,
    transfer: []?usize,
    factors: []Factor,
    messages: pack.Packing,
    ordinary: usize,

    pub fn deinit(p: *Plan) void {
        p.allocator.free(p.table);
        p.assignment.deinit();
        p.allocator.free(p.rails);
        p.allocator.free(p.moves);
        p.allocator.free(p.transfer);
        p.allocator.free(p.factors);
        p.messages.deinit();
        p.* = undefined;
    }

    pub fn issue(a: A, l: Layout, j: Jobs, b: Limits) !Plan {
        const s = try l.shape();
        const c = l.channels;
        const T = c.factors;
        const Q = c.quantum;
        if (j.tasks.len == 0 or j.owners.len != s.intervals or b.port_bits == 0) return error.InvalidShape;
        const d = s.dimensions;
        const table = try a.alloc(usize, try mul(d, j.tasks.len));
        errdefer a.free(table);
        @memset(table, 0);
        for (j.tasks, 0..) |v, i| {
            if (v.header == 0 or v.work == 0) return error.InvalidTask;
            table[i * d + l.axes] = v.work;
            table[i * d + l.axes + 2] = v.header;
        }
        for (j.owners, 0..) |v, i| {
            if (v >= j.tasks.len) return error.InvalidTask;
            const row = table[v * d ..][0..d];
            const k = i / s.per_axis;
            row[k] = try add(row[k], Q);
            row[d - 1] = try add(row[d - 1], b.port_bits);
        }
        var ordinary: usize = 0;
        for (j.messages) |x| {
            ordinary = try add(ordinary, x.bits);
            for ([_]usize{ x.from, x.to }) |v| {
                if (v >= j.tasks.len) return error.InvalidTask;
                const row = table[v * d ..][0..d];
                row[d - 2] = try add(row[d - 2], x.bits);
                row[d - 1] = try add(row[d - 1], b.port_bits);
            }
        }
        for (table) |x| if (x > b.task_bound) return error.TaskLimit;
        if (b.strict and (@as(u128, T) * c.per_factor != 16 * @as(u128, c.lambda) or ordinary > c.lambda / 64))
            return error.MessageCapacity;
        var assignment = try balance.allocate(a, table, d, T, b.denominator);
        errdefer assignment.deinit();
        try assignment.fair(b.additive);
        const factors = try a.alloc(Factor, T);
        errdefer a.free(factors);
        for (factors, 0..) |*f, i| f.* = .{ .work = assignment.loads[i * d + l.axes], .description = assignment.loads[i * d + d - 1] };
        const rails = try a.alloc(usize, s.intervals);
        errdefer a.free(rails);
        const transfer = try a.alloc(?usize, s.intervals);
        errdefer a.free(transfer);
        @memset(transfer, null);
        var moves: std.ArrayList(Move) = .empty;
        defer moves.deinit(a);
        var links: std.ArrayList(pack.Message) = .empty;
        defer links.deinit(a);
        for (j.messages) |x| try links.append(a, .{ .from = assignment.owners[x.from], .to = assignment.owners[x.to], .bits = x.bits });
        const old = try a.alloc(usize, s.per_axis);
        defer a.free(old);
        for (0..l.axes) |axis| {
            const off = axis * s.per_axis;
            for (j.owners[off..][0..s.per_axis], old) |task, *v| v.* = assignment.owners[task];
            const new = try balance.restore(a, old, T);
            defer a.free(new);
            @memcpy(rails[off..][0..s.per_axis], new);
            for (old, new, 0..) |u, v, i| {
                if (u == v) continue;
                const n = try mul(2, Q);
                transfer[off + i] = links.items.len;
                try moves.append(a, .{ .interval = off + i, .link = links.items.len });
                try links.append(a, .{ .from = v, .to = u, .bits = n });
                for ([_]usize{ u, v }) |w| factors[w].moved = try add(factors[w].moved, n);
            }
        }
        var messages = try pack.Packing.init(a, c, links.items);
        errdefer messages.deinit();
        if (b.strict and messages.raw > c.lambda / 2) return error.MessageCapacity;
        for (messages.links) |link| {
            const n = link.message.bits;
            const pieces = if (n == 0) 0 else 1 + (link.start % Q + n - 1) / Q;
            for ([_]usize{ link.message.from, link.message.to }) |v| factors[v].ports = try add(factors[v].ports, pieces);
        }
        for (factors, messages.loads) |*f, v| {
            if (b.strict and (f.moved > c.lambda / 16 / T or v.raw > c.lambda / T or
                @as(u128, v.padded) * T > 2 * @as(u128, c.lambda))) return error.IncidentLimit;
            // Include explicit gather work and one instruction per
            // message piece and assigned rail interval.
            const rail_pins = try mul(l.axes, l.p);
            const locations = try add(try add(f.ports, rail_pins / Q), c.per_factor / Q);
            f.description = try add(f.description, try mul(locations, b.port_bits));
            f.work = try add(f.work, try add(try mul(2, rail_pins), try add(c.per_factor, locations)));
            if (f.description > b.auxiliary) return error.AuxiliaryLimit;
            if (f.work > b.work) return error.WorkLimit;
        }
        return .{ .allocator = a, .layout = l, .table = table, .assignment = assignment, .rails = rails, .moves = try moves.toOwnedSlice(a), .transfer = transfer, .factors = factors, .messages = messages, .ordinary = ordinary };
    }

    pub fn verify(p: Plan, a: A, l: Layout, j: Jobs, b: Limits) !void {
        var q = try issue(a, l, j, b);
        defer q.deinit();
        if (!std.meta.eql(l, p.layout) or p.ordinary != q.ordinary or !std.mem.eql(usize, p.table, q.table) or
            !std.mem.eql(usize, p.rails, q.rails) or !std.mem.eql(?usize, p.transfer, q.transfer)) return error.InvalidAssignment;
        inline for (.{ "moves", "factors" }) |key| {
            if (@field(p, key).len != @field(q, key).len) return error.InvalidAssignment;
            for (@field(p, key), @field(q, key)) |x, y| if (!std.meta.eql(x, y)) return error.InvalidAssignment;
        }
        try p.assignment.verify(a, q.table, (try l.shape()).dimensions, l.channels.factors, b.denominator);
        const links = try a.alloc(pack.Message, q.messages.links.len);
        defer a.free(links);
        for (links, q.messages.links) |*x, link| x.* = link.message;
        try p.messages.verify(a, l.channels, links);
    }

    /// The message word for fixed main/side bits and exterior rails.
    /// Its active length includes the unique padding and rail messages.
    pub fn word(p: Plan, a: A, free: []const u1, endpoints: []const [2]u1) ![]u1 {
        if (free.len != p.ordinary or endpoints.len != (try p.layout.shape()).rails) return error.InvalidShape;
        const q = p.layout.channels.quantum;
        const raw = try a.alloc(u1, p.messages.raw);
        defer a.free(raw);
        @memcpy(raw[0..free.len], free);
        for (p.moves) |v| {
            const l = p.messages.links[v.link];
            for (endpoints[v.interval * q ..][0..q], 0..) |pair, i| raw[l.input + 2 * i ..][0..2].* = pair;
        }
        return p.messages.encode(a, raw);
    }

    /// Check all forwarded rail bits, then return the original message
    /// bits in task order. No free bit is introduced by a move.
    pub fn recover(p: Plan, a: A, w: []const u1, endpoints: []const [2]u1) ![]u1 {
        if (endpoints.len != (try p.layout.shape()).rails) return error.InvalidShape;
        const q = p.layout.channels.quantum;
        const raw = try p.messages.decode(a, w);
        defer a.free(raw);
        for (p.moves) |v| {
            const l = p.messages.links[v.link];
            for (endpoints[v.interval * q ..][0..q], 0..) |pair, i|
                if (!std.mem.eql(u1, &pair, raw[l.input + 2 * i ..][0..2])) return error.InvalidTransfer;
        }
        return a.dupe(u1, raw[0..p.ordinary]);
    }
};

pub const Hardware = struct {
    layout: Layout,
    wire: router.Hardware,
    tape: router.Hardware,

    pub fn deinit(h: *Hardware) void {
        h.wire.deinit();
        h.tape.deinit();
        h.* = undefined;
    }

    pub fn init(a: A, l: Layout, b: sc.Limits) !Hardware {
        const s = try l.shape();
        var wire = try router.Hardware.init(a, s.wire, b);
        errdefer wire.deinit();
        return .{ .layout = l, .wire = wire, .tape = try router.Hardware.init(a, s.tape, b) };
    }

    pub fn assign(h: Hardware, a: A, p: Plan) !Routing {
        const s = try h.layout.shape();
        if (!std.meta.eql(h.layout, p.layout) or p.rails.len != s.intervals) return error.InvalidShape;
        const wires = try a.alloc(router.Plan, h.layout.axes);
        var made: usize = 0;
        errdefer {
            for (wires[0..made]) |*v| v.deinit();
            a.free(wires);
        }
        for (wires, 0..) |*v, i| {
            v.* = try h.wire.configure(a, p.rails[i * s.per_axis ..][0..s.per_axis]);
            made += 1;
        }
        var tape = try h.tape.configure(a, p.messages.destination);
        errdefer tape.deinit();
        return .{ .allocator = a, .wires = wires, .tape = tape, .pieces = try p.messages.pieces(a, tape.inverse) };
    }
};

pub const Routing = struct {
    allocator: A,
    wires: []router.Plan,
    tape: router.Plan,
    pieces: []pack.Piece,

    pub fn deinit(r: *Routing) void {
        for (r.wires) |*w| w.deinit();
        r.allocator.free(r.wires);
        r.tape.deinit();
        r.allocator.free(r.pieces);
        r.* = undefined;
    }

    pub fn verify(r: Routing, a: A, h: Hardware, p: Plan) !void {
        const s = try p.layout.shape();
        if (!std.meta.eql(h.layout, p.layout) or r.wires.len != p.layout.axes or p.rails.len != s.intervals)
            return error.InvalidShape;
        for (r.wires, 0..) |v, i| try v.verify(a, h.wire, p.rails[i * s.per_axis ..][0..s.per_axis]);
        try r.tape.verify(a, h.tape, p.messages.destination);
        const expected = try p.messages.pieces(a, r.tape.inverse);
        defer a.free(expected);
        if (r.pieces.len != expected.len) return error.InvalidAssignment;
        for (r.pieces, expected) |x, y| if (!std.meta.eql(x, y)) return error.InvalidAssignment;
    }
};

test "public plan moves exact excess, both ends reach their old task, shared bits remain free" {
    const t = std.testing;
    const a = t.allocator;
    const l = Layout{ .axes = 2, .p = 2, .intervals = 1, .channels = .{ .factors = 2, .quantum = 1, .lambda = 16, .per_factor = 32 } };
    const j = Jobs{ .tasks = &.{ .{ .work = 8 }, .{ .work = 9 }, .{ .work = 3 } }, .owners = &.{ 0, 0, 0, 0, 1, 1, 1, 1 }, .messages = &.{ .{ .from = 0, .to = 1, .bits = 2 }, .{ .from = 2, .to = 2, .bits = 1 } } };
    var p = try Plan.issue(a, l, j, .{});
    defer p.deinit();
    try p.verify(a, l, j, .{});
    try t.expectEqual(4, p.moves.len);
    try t.expectEqual(11, p.messages.raw);
    const bits = [_]u1{ 1, 1, 0 };
    const rails = [_][2]u1{ .{ 1, 0 }, .{ 1, 1 }, .{ 0, 1 }, .{ 0, 0 } } ** 2;
    const w = try p.word(a, &bits, &rails);
    defer a.free(w);
    const recovered = try p.recover(a, w, &rails);
    defer a.free(recovered);
    try t.expectEqualSlices(u1, &bits, recovered);
    const x = p.messages.links[p.moves[0].link];
    w[x.start] ^= 1;
    try t.expectError(error.InvalidTransfer, p.recover(a, w, &rails));
    var h = try Hardware.init(a, l, .{});
    defer h.deinit();
    var r = try h.assign(a, p);
    defer r.deinit();
    try r.verify(a, h, p);
    try t.expectError(error.TaskLimit, Plan.issue(a, l, j, .{ .task_bound = 1 }));
    try t.expectError(error.MessageCapacity, Plan.issue(a, l, j, .{ .strict = true }));
    try t.expectError(error.WorkLimit, Plan.issue(a, l, j, .{ .work = 1 }));
    try t.expectError(error.AuxiliaryLimit, Plan.issue(a, l, j, .{ .auxiliary = 1 }));
}

test "paper padding and incident inequalities hold on a concrete balanced load" {
    const t = std.testing;
    const l = Layout{ .axes = 1, .p = 2, .intervals = 2, .channels = .{ .factors = 2, .quantum = 1, .lambda = 128, .per_factor = 1024 } };
    const jobs = Jobs{ .tasks = &.{ .{ .work = 3 }, .{ .work = 3 } }, .owners = &.{ 0, 0, 1, 1 }, .messages = &.{ .{ .from = 0, .to = 1, .bits = 1 }, .{ .from = 1, .to = 0, .bits = 1 } } };
    var p = try Plan.issue(t.allocator, l, jobs, .{ .strict = true, .additive = 0 });
    defer p.deinit();
    try t.expectEqual(0, p.moves.len);
    try t.expectEqual(2, p.messages.active);
}
