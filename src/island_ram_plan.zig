//! Input contract of the §11 signed graph-block compiler.
//! A Plan has physical open inputs and shared bits. A descriptor places
//! each logical pin once and may also fix selected physical settings.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const tasks = @import("tasks.zig");
const tree = tasks.tree;

pub const Limits = struct {
    bits: u8 = 32,
    code: usize = 1 << 20,
    data: usize = 1 << 20,
    capacity: usize = 1 << 21,
    steps: usize = 1 << 20,
    pins: usize = 1 << 24,
    /// Sum of local alternatives, charging one slot for an empty menu.
    settings: usize = 1 << 16,
    /// Includes all messages across all alternatives, including zero pads.
    messages: usize = 1 << 24,
    queries: usize = 1 << 20,
    table_words: usize = 1 << 20,
    /// Read budget for validating plans, key headers and advice rows.
    reads: u128 = 1 << 30,

    pub fn check(b: Limits) !void {
        if (b.bits < 5 or b.bits > 128) return error.InvalidWidth;
    }
};

pub const Statistics = struct {
    pins: usize = 0,
    settings: usize = 0,
    messages: usize = 0,
    active: usize = 0,
    queries: usize = 0,
    reads: u128 = 0,
    tables: usize = 0,
    table_words: usize = 0,
    message_words: usize = 0,
    /// Number of contiguous runs of input bits within single words.
    spans: usize = 0,

    pub fn charge(s: *Statistics, b: Limits, n: u128) !void {
        if (n > b.reads - s.reads) return error.ReadLimit;
        s.reads += n;
    }
};

pub const Fixed = struct { physical: usize, value: u1 };
pub const Setting = struct {
    plan: tasks.Plan,
    /// Logical input number to physical offset, omitting fixed settings.
    /// Without a map, use increasing physical offsets.
    external: ?[]const usize = null,
    fixed: []const Fixed = &.{},

    pub fn pins(t: Setting) !usize {
        if (t.fixed.len > t.plan.report.open) return error.InvalidPinCount;
        const n = t.plan.report.open - t.fixed.len;
        if (t.external) |order| if (order.len != n) return error.InvalidPinCount;
        return n;
    }

    pub fn inverse(t: Setting, a: A) ![]Source {
        const n = try t.pins();
        const out = try a.alloc(Source, t.plan.report.open);
        errdefer a.free(out);
        @memset(out, .vacant);
        for (t.fixed) |f| {
            if (f.physical >= out.len or out[f.physical] != .vacant) return error.InvalidPlacement;
            out[f.physical] = .{ .fixed = f.value };
        }
        if (t.external) |order| {
            for (order, 0..) |p, i| {
                if (p >= out.len or out[p] != .vacant) return error.InvalidPlacement;
                out[p] = .{ .external = i };
            }
        } else {
            var next: usize = 0;
            for (out) |*p| if (p.* == .vacant) {
                p.* = .{ .external = next };
                next += 1;
            };
            if (next != n) return error.InvalidPinCount;
        }
        return out;
    }

    pub fn physical(t: Setting, a: A, input: []const u1) ![]u1 {
        if (input.len != try t.pins()) return error.InvalidPinCount;
        const order = try t.inverse(a);
        defer a.free(order);
        const out = try a.alloc(u1, order.len);
        for (out, order) |*v, x| v.* = switch (x) {
            .external => |i| input[i],
            .fixed => |z| z,
            .vacant => unreachable,
        };
        return out;
    }

    /// A task reads only its own local addresses. Each open bit is
    /// consumed once and each active message bit twice, even on a loop.
    /// Padding is inaccessible to all dictionary queries.
    pub fn check(t: Setting, a: A, b: Limits, u: *Statistics) !void {
        const p = t.plan;
        const r = p.report;
        if (r.traffic > b.messages - u.messages) return error.MessageLimit;
        if (p.queries.len > b.queries - u.queries) return error.QueryLimit;
        if (r.padding > r.traffic or p.padding.len != r.padding or p.active.len != r.traffic - r.padding or
            @as(u128, r.open) + 2 * @as(u128, r.traffic) != r.reads or p.deliveries.len != r.reads)
            return error.InconsistentPlan;
        u.messages += r.traffic;
        u.active += p.active.len;
        u.queries += p.queries.len;
        try u.charge(b, @as(u128, p.tasks.len) + r.reads + r.traffic);
        const marks = try a.alloc(u2, r.traffic);
        defer a.free(marks);
        @memset(marks, 0);
        for (p.padding) |i| {
            if (i >= marks.len or marks[i] != 0) return error.InvalidPadding;
            marks[i] = 1;
        }
        for (p.active) |i| {
            if (i >= marks.len or marks[i] != 0) return error.InvalidPadding;
            marks[i] = 2;
        }
        const offsets = try a.alloc(usize, p.tasks.len);
        defer a.free(offsets);
        var n: usize = 0;
        for (p.tasks, offsets) |c, *v| {
            if (c.reads > r.reads - n) return error.InconsistentPlan;
            v.* = n;
            n += c.reads;
        }
        if (n != r.reads) return error.InconsistentPlan;
        const at = try a.alloc(?usize, n);
        defer a.free(at);
        @memset(at, null);
        for (p.deliveries, 0..) |delivery, i| {
            const x = delivery.source;
            if (delivery.task >= p.tasks.len or x.local >= p.tasks[delivery.task].reads or x.open != (i < r.open))
                return error.InvalidDelivery;
            const j = offsets[delivery.task] + x.local;
            if (x.open) {
                if (x.index != i or delivery.padding) return error.InvalidDelivery;
            } else {
                if (x.index != (i - r.open) % r.traffic or delivery.padding != (marks[x.index] == 1))
                    return error.InvalidDelivery;
            }
            if (at[j] != null) return error.InvalidDelivery;
            at[j] = i;
        }
        var remaining = r.reads - 2 * r.padding;
        for (p.queries) |q| {
            if (q.task >= p.tasks.len or q.recipe >= p.recipes.len or q.locations.len != p.recipes[q.recipe].inputs or
                q.locations.len > remaining or q.locations.len > r.max_inputs)
                return error.InvalidQuery;
            remaining -= q.locations.len;
            for (q.locations) |x| {
                if (x.local >= p.tasks[q.task].reads) return error.InvalidQuery;
                const j = offsets[q.task] + x.local;
                const k = at[j] orelse return error.RepeatedInput;
                const actual = p.deliveries[k];
                if (actual.padding or !std.meta.eql(actual.source, x)) return error.InvalidQuery;
                at[j] = null;
            }
        }
        if (remaining != 0) return error.MissingInput;
    }
};

pub const Source = union(enum) { vacant, external: usize, fixed: u1 };

pub const Block = struct {
    settings: []const Setting,
    /// Declare the arity explicitly when the local sum is empty.
    pins: ?usize = null,

    pub fn width(x: Block) !usize {
        const n = x.pins orelse if (x.settings.len != 0) try x.settings[0].pins() else return error.InvalidPinCount;
        for (x.settings) |t| if (try t.pins() != n) return error.InvalidPinCount;
        return n;
    }
};

pub const Choice = struct {
    setting: usize,
    /// Full physical message. Nonzero padding rejects the path.
    shared: []const u1 = &.{},
};

pub fn inspect(blocks: []const Block, b: Limits) !Statistics {
    try b.check();
    var u = Statistics{};
    for (blocks) |x| {
        const count = @max(1, x.settings.len);
        if (count > b.settings - u.settings) return error.SettingLimit;
        u.settings += count;
        const n = try x.width();
        if (n > b.pins - u.pins) return error.PinLimit;
        u.pins += n;
    }
    return u;
}

/// Independent reference semantics. Call on the checked plans supplied
/// to Program.compile. The output is a single coefficient in {-1,0,1}.
pub fn evaluate(a: A, blocks: []const Block, d: tree.Dictionary, open: []const u1, choices: []const Choice) !i8 {
    if (blocks.len != choices.len) return error.InvalidChoice;
    var base: usize = 0;
    var product: i8 = 1;
    for (blocks, choices) |block, pick| {
        const n = try block.width();
        if (n > open.len - base) return error.InvalidPinCount;
        if (pick.setting >= block.settings.len) return error.InvalidChoice;
        const s = block.settings[pick.setting];
        const input = try s.physical(a, open[base..][0..n]);
        defer a.free(input);
        product *= try s.plan.evaluate(a, d, input, pick.shared, null);
        base += n;
    }
    if (base != open.len) return error.InvalidPinCount;
    return product;
}
