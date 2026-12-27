//! Compile the six local maps of one §10.2 histogram. The order of the
//! factors is a local sum over a code. Selector tests occur at both ends.
const std = @import("std");
const math = std.math;
const t = std.testing;
const A = std.mem.Allocator;
const book = @import("motif_book.zig");
const tree = @import("task_tree.zig");
const truth = @import("task_truth.zig");
const hist = @import("histogram.zig");
const six = @import("energy.zig").six;

pub const Limits = struct {
    orders: usize = 64,
    words: usize = 1 << 20,
    lookup: tree.Limits = .{ .key_bits = 1 << 19, .scratch_bits = 1 << 19, .operations = 1 << 30 },
};

pub const Order = struct { ids: []const usize, code: []const u1 };

/// The caller may omit selectors on locally eliminated edges only when
/// the code is uniquely determined by the histogram.
pub const Options = struct {
    fixed: [8]bool = @splat(false),
};

pub const Shape = struct {
    inputs: usize,
    demand: usize,
    /// Offset to the start of the field, including its selector when present.
    first: [8]?usize,
    /// Offset to the first payload bit, after the selector.
    payload: [8]?usize,
};

const Children = std.ArrayList(tree.Child);
const Fields = std.ArrayList(tree.Slice);

fn arg(i: usize, n: usize) tree.Slice {
    return .{ .source = .argument, .first = i, .count = n };
}
fn bind(n: usize) tree.Slice {
    return .{ .source = .bound, .count = n };
}
fn bit(fields: []const tree.Slice, id: usize) !tree.Slice {
    var i = id;
    for (fields) |s| {
        if (i < s.count) return switch (s.source) {
            .zero => .{ .source = .zero },
            .argument => arg(s.first + i, 1),
            else => error.InvalidSlice,
        };
        i -= s.count;
    }
    return error.InvalidSlice;
}

const Body = struct {
    b: *truth.Builder,
    list: Children = .empty,
    masked: bool,

    fn map(body: *Body, data: []const i8, fields: []const tree.Slice) !void {
        var width: usize = 0;
        for (fields) |s| width = try math.add(usize, width, s.count);
        const b = body.b;
        const dest = try b.mem.alloc(tree.Slice, fields.len + @as(usize, @intFromBool(body.masked)));
        if (body.masked) dest[0] = bind(1);
        @memcpy(dest[@intFromBool(body.masked)..], fields);
        const root = if (body.masked) try b.masked(width, data) else try b.table(width, data);
        try body.list.append(b.mem, .{ .root = root, .fields = dest });
    }

    fn require(body: *Body, i: usize, v: u1) !void {
        try body.map(if (v == 1) &.{ 0, 1 } else &.{ 1, 0 }, &.{arg(i, 1)});
    }

    fn connect(body: *Body, links: []const book.Link, fields: []const tree.Slice) !void {
        for (links) |link| {
            const x = try bit(fields, link.x);
            if (link.y) |y| {
                try body.map(&.{ 1, 0, 0, 1 }, &.{ x, try bit(fields, y) });
            } else try body.map(&.{ 1, 0 }, &.{x});
        }
    }
};

pub const Occurrence = struct {
    /// All literals in the descriptor are allocated together. The checked
    /// catalog must outlive this object. Output recipes are independent.
    arena: std.heap.ArenaAllocator,
    row: book.Row,
    catalog: hist.Catalog,
    actual: [2]usize,
    widths: [8]usize,
    orders: []const Order,
    selector: usize,
    exponent: i128,
    limits: Limits,

    pub fn deinit(o: *Occurrence) void {
        o.arena.deinit();
        o.* = undefined;
    }

    pub fn init(a: A, source: book.Book, index: usize, actual: [2]usize, counts: []const usize, limits: Limits) !Occurrence {
        if (index >= source.rows.len or index >= source.menu.entries.len) return error.InvalidIndex;
        const row = source.rows[index];
        const cat = source.menu.entries[index].catalog;
        var h = try hist.Histogram.init(a, cat, counts);
        defer h.deinit();
        if (h.length == 0 or (actual[0] == 0 and actual[1] == 0)) return error.NoncanonicalZero;
        for (actual, row.demand) |x, y| if (x > try math.mul(usize, y, h.length)) return error.InsufficientWidth;
        const count = try h.orders();
        if (count > limits.orders) return error.TooManyOrders;
        if (try math.add(usize, h.length, h.selector) > limits.words / count) return error.WordLimit;
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        const orders = try arena.allocator().alloc(Order, count);
        for (orders, 0..) |*order, i| {
            const ids = try h.order(arena.allocator(), i);
            order.* = .{ .ids = ids, .code = try h.encode(arena.allocator(), ids) };
        }
        return .{ .arena = arena, .row = row, .catalog = cat, .actual = actual, .widths = h.widths[0..8].*, .orders = orders, .selector = h.selector, .exponent = h.exponent, .limits = limits };
    }

    pub fn shape(o: Occurrence, role: usize, opts: Options) !Shape {
        if (role >= 6) return error.InvalidIndex;
        const n = book.demandLeg(role, o.actual);
        var result = Shape{ .inputs = n, .demand = n, .first = @splat(null), .payload = @splat(null) };
        for (six.supply, o.widths, opts.fixed, 0..) |e, w, fixed, j| {
            if (fixed and o.orders.len != 1) return error.AmbiguousSelector;
            if (!book.incident(e, role)) continue;
            result.first[j] = result.inputs;
            if (!fixed) result.inputs = try math.add(usize, result.inputs, o.selector);
            result.payload[j] = result.inputs;
            result.inputs = try math.add(usize, result.inputs, w - o.selector);
        }
        return result;
    }

    // With multiple orders, an auxiliary index selects one summand. For
    // each order a bound bit records whether this index equals its number.
    // All factors of an inactive summand return one, including selector tests.
    fn term(o: Occurrence, b: *truth.Builder, role: usize, s: Shape, k: usize, i: usize) !usize {
        const order = o.orders[i];
        var body = Body{ .b = b, .masked = k != 0 };
        if (k != 0) {
            const data = try b.mem.alloc(i8, try book.power(k + 1));
            for (data, 0..) |*v, j| v.* = @intFromBool((j / 2 == i) == (j % 2 != 0));
            const guard = try b.table(k + 1, data);
            try body.list.append(b.mem, .{ .root = guard, .fields = try b.mem.dupe(tree.Slice, &.{ arg(0, k), bind(1) }) });
        }
        var pos: [8]usize = @splat(0);
        for (s.first, s.payload, 0..) |start, y, j| {
            const x = start orelse continue;
            if (x != y.?) for (order.code, 0..) |v, n| try body.require(k + x + n, v);
            pos[j] = y.?;
        }
        var demand: usize = 0;
        const leg = book.demandLeg(role, o.row.demand);
        for (order.ids) |id| {
            const used = @min(s.demand - demand, leg);
            var fs: Fields = .empty;
            if (used > 0) try fs.append(b.mem, arg(k + demand, used));
            demand += used;
            if (used < leg) try fs.append(b.mem, .{ .source = .zero, .count = leg - used });
            for (o.catalog.kinds[id].widths, s.first, 0..) |w, x, j| {
                if (x == null or w == 0) continue;
                try fs.append(b.mem, arg(k + pos[j], w));
                pos[j] += w;
            }
            switch (o.row.kinds[id]) {
                .dense => |rows| try body.map(rows[role], fs.items),
                .route => |links| try body.connect(links[role], fs.items),
            }
        }
        if (demand != s.demand) return error.InsufficientWidth;
        for (s.payload, o.widths, pos) |start, w, end| if (start) |x| {
            if (end - x != w - o.selector) return error.InvalidShape;
        };
        if (body.list.items.len == 0) try body.map(&.{1}, &.{});
        return b.join(k + s.inputs, .{ .summed = @intFromBool(k != 0), .children = body.list.items });
    }

    pub fn append(o: Occurrence, b: *truth.Builder, role: usize, opts: Options) !usize {
        const start = b.nodes.items.len;
        errdefer b.nodes.shrinkRetainingCapacity(start);
        const s = try o.shape(role, opts);
        const k = math.log2_int_ceil(usize, o.orders.len);
        if (try math.add(usize, s.inputs, k) > b.max_nodes) return error.KeyTooLong;
        if (k == 0) return o.term(b, role, s, 0, 0);
        if (try book.power(k + 1) > o.limits.words) return error.WordLimit;
        var children: Children = .empty;
        const size = try book.power(k);
        if (size > o.orders.len) {
            const valid = try b.mem.alloc(i8, size);
            for (valid, 0..) |*v, i| v.* = @intFromBool(i < o.orders.len);
            const test_root = try b.table(k, valid);
            try children.append(b.mem, .{ .root = test_root, .fields = try b.mem.dupe(tree.Slice, &.{bind(k)}) });
        }
        const fields = try b.mem.dupe(tree.Slice, &.{ bind(k), arg(0, s.inputs) });
        for (0..o.orders.len) |i| {
            const root = try o.term(b, role, s, k, i);
            try children.append(b.mem, .{ .root = root, .fields = fields });
        }
        return b.join(s.inputs, .{ .summed = k, .children = children.items });
    }

    pub fn compile(o: Occurrence, a: A, role: usize, opts: Options) !truth.Recipe {
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        var b = truth.Builder{ .mem = arena.allocator(), .max_nodes = o.limits.lookup.key_bits };
        _ = try o.append(&b, role, opts);
        const p = try (try b.finish()).prepare(a, o.limits.lookup);
        return .{ .arena = arena, .prepared = p };
    }
};

fn branches(a: A) !void {
    var m = book.routed(.{ 1, 1 }, .m);
    var n = book.routed(.{ 1, 1 }, .n);
    m.exponent = -1;
    n.exponent = -1;
    const def = book.Definition{ .direction = .{ 1, 1 }, .terms = &.{ m, n } };
    var b = try book.Book.init(a, 1, 1, &.{def}, .{});
    defer b.deinit();
    try t.expectError(error.TooManyOrders, Occurrence.init(a, b, 0, .{ 3, 2 }, &.{ 2, 1 }, .{ .orders = 2 }));
    var o = try Occurrence.init(a, b, 0, .{ 3, 2 }, &.{ 2, 1 }, .{});
    defer o.deinit();
    try t.expectEqual(3, o.orders.len);
    try t.expectEqual(-3, o.exponent);
    try t.expectError(error.AmbiguousSelector, o.shape(0, .{ .fixed = @splat(true) }));
    for (0..6) |role| {
        var p = try o.compile(a, role, .{});
        defer p.deinit();
        const s = try o.shape(role, .{});
        const args = try a.alloc(u1, s.inputs);
        defer a.free(args);
        for (o.orders) |order| {
            @memset(args, 0);
            for (s.first) |first| if (first) |i| {
                @memcpy(args[i..][0..o.selector], order.code);
            };
            // The all-zero payload is accepted at every party. It must
            // contribute exactly one, even with a spare index code.
            try t.expectEqual(1, try p.prepared.evaluate(a, args));
            for (s.first) |first| if (first) |i| {
                args[i] ^= 1;
                try t.expectEqual(0, try p.prepared.evaluate(a, args));
                args[i] ^= 1;
            };
            if (role == 2) {
                // Change the visible CD bit and the corresponding CM or
                // CN payload, keeping AB on a separate path through C.
                args[0] = 1;
                try t.expectEqual(0, try p.prepared.evaluate(a, args));
                args[s.payload[if (order.ids[0] == 0) 2 else 6].?] = 1;
                try t.expectEqual(1, try p.prepared.evaluate(a, args));
            }
            if (role == 3) {
                // Last CD endpoint is pinned to zero at both ends.
                const j: usize = if (order.ids[2] == 0) 7 else 3;
                args[s.payload[j].? + o.widths[j] - o.selector - 1] = 1;
                try t.expectEqual(0, try p.prepared.evaluate(a, args));
            }
        }
    }
}

test "three ordered selectors, spare index, unequal port words and demand pinning" {
    try branches(t.allocator);
}

fn single(a: A) !void {
    var term = book.routed(.{ 2, 0 }, .m);
    term.widths[1] = 1;
    const def = book.Definition{ .direction = .{ 1, 0 }, .terms = &.{term} };
    var b = try book.Book.init(a, 2, 1, &.{def}, .{});
    defer b.deinit();
    var o = try Occurrence.init(a, b, 0, .{ 1, 0 }, &.{1}, .{});
    defer o.deinit();
    const opts = Options{ .fixed = @splat(true) };
    var p = try o.compile(a, 0, opts);
    defer p.deinit();
    try t.expectEqual(1, try p.prepared.evaluate(a, &.{ 1, 1, 0, 0 }));
    try t.expectEqual(0, try p.prepared.evaluate(a, &.{ 1, 1, 1, 0 }));
    try t.expectEqual(0, try p.prepared.evaluate(a, &.{ 1, 1, 0, 1 }));
}

test "eliminate locally determined codes and force an unused path bit" {
    try t.checkAllAllocationFailures(t.allocator, single, .{});
}

test "mixed negative rows and high and low selector suffixes" {
    const a = t.allocator;
    const one: []const i8 = &.{1};
    const z: []const i8 = &.{ 1, 0 };
    var hi = book.Term{ .class = .high, .exponent = 2, .maps = .{ .dense = .{ z, z, one, one, one, one } } };
    var lo = hi;
    lo.class = .low;
    lo.exponent = -3;
    hi.maps.dense[4] = &.{-1};
    var hi2 = hi;
    hi2.maps.dense[4] = one;
    var lo2 = lo;
    lo2.maps.dense[4] = &.{-1};
    const def = book.Definition{ .direction = .{ 1, 0 }, .terms = &.{ book.routed(.{ 1, 0 }, .n), hi, hi2, lo, lo2 }, .correction_bits = 1, .precision = .{ .width = 1, .high = 2, .low = 1, .extra = 2, .selector_bits = 1 } };
    var b = try book.Book.init(a, 1, 1, &.{def}, .{});
    defer b.deinit();
    var o = try Occurrence.init(a, b, 0, .{ 2, 0 }, &.{ 0, 1, 0, 1, 0 }, .{});
    defer o.deinit();
    var p = try o.compile(a, 4, .{});
    defer p.deinit();
    const s = try o.shape(4, .{});
    const args = try a.alloc(u1, s.inputs);
    defer a.free(args);
    for (o.orders) |order| {
        for (s.first) |first| if (first) |x| {
            @memcpy(args[x..][0..o.selector], order.code);
        };
        try t.expectEqual(-1, try p.prepared.evaluate(a, args));
        // All words change to a different high or low fine type. The
        // selector is well-formed but violates the given histogram.
        for (s.first) |first| if (first) |x| {
            args[x + 2] ^= 1;
        };
        try t.expectEqual(0, try p.prepared.evaluate(a, args));
    }
}
