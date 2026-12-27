//! Emit one finite §11 program per distinct external exponent. The
//! resulting machines own their images and can outlive the graph family.
const std = @import("std");
const A = std.mem.Allocator;
const t = std.testing;
const math = std.math;
const tasks = @import("factor_tasks.zig");
const ram = @import("island_ram.zig");
const Sum = @import("wide.zig").Sum;

const Row = struct {
    power: i256,
    id: usize,
    fn less(_: void, x: Row, y: Row) bool {
        return x.power < y.power or (x.power == y.power and x.id < y.id);
    }
};

pub const Bucket = struct {
    exponent: i256,
    /// Indices in the Terminal, in the order in which the RAM guesses them.
    indices: []const usize,
    program: ram.Program,
};

pub const Batch = struct {
    arena: std.heap.ArenaAllocator,
    pins: usize,
    buckets: []Bucket,

    pub fn deinit(b: *Batch) void {
        for (b.buckets) |*q| q.program.deinit();
        b.arena.deinit();
        b.* = undefined;
    }

    /// Each exponent gets one processor cell handling a single graph
    /// block. Pass the declared order if pins were already permuted.
    /// Returned descriptors borrow the programs and the supplied order.
    pub fn descriptors(b: Batch, a: A, pins_per_factor: usize, order: []const usize) ![]ram.Descriptor {
        if (pins_per_factor == 0 or !math.isPowerOfTwo(order.len) or try math.mul(usize, pins_per_factor, order.len) != b.pins) return error.InvalidShape;
        const seen = try @import("layout.zig").mask(a, order.len, order);
        defer a.free(seen);
        const rows = try a.alloc(ram.Descriptor, b.buckets.len);
        errdefer a.free(rows);
        for (rows, b.buckets) |*r, *v| {
            r.* = .{ .exponent = math.cast(i64, v.exponent) orelse return error.Exponent, .programs = @as(*const [1]ram.Program, &v.program), .order = order };
        }
        return rows;
    }

    /// Exact contract work per external assignment, including rejections.
    pub fn work(b: Batch, limit: u128) !u128 {
        var total: u128 = 0;
        for (b.buckets) |v| {
            const i = v.program.image;
            const count = try ram.Counter.assignments(i.menus, (limit - total) / i.steps);
            total += count * i.steps;
        }
        return total;
    }

    /// Sum the signed and unsigned RAM evaluations. Charge every
    /// attempted branch at the clock length of its own processor.
    pub fn contract(b: Batch, a: A, open: []const u1, steps: u128) !tasks.Result {
        if (open.len != b.pins) return error.InvalidShape;
        var result = tasks.Result{ .allocator = a };
        errdefer result.deinit();
        for (b.buckets) |v| {
            const x = try v.program.contract(a, open, steps - result.work);
            result.work += x.work;
            result.paths = try math.add(u128, result.paths, x.surviving);
            var term = try Sum.fromInt(a, x.value);
            defer term.deinit(a);
            try result.value.appendShifted(a, term, math.cast(i128, v.exponent) orelse return error.Exponent, false);
        }
        return result;
    }

    pub fn verify(b: Batch, a: A, c: tasks.Terminal, limits: ram.Limits) !void {
        if (b.pins != c.pins or b.buckets.len == 0) return error.InvalidShape;
        var n: usize = 0;
        for (b.buckets, 0..) |v, i| {
            if (i != 0 and b.buckets[i - 1].exponent >= v.exponent) return error.InvalidOrder;
            if (v.indices.len == 0 and (c.terms.len != 0 or v.exponent != 0)) return error.InvalidCount;
            const settings = try a.alloc(ram.Setting, v.indices.len);
            defer a.free(settings);
            for (v.indices, settings, 0..) |id, *dst, k| {
                if (id >= c.terms.len or c.terms[id].exponent != v.exponent or (k > 0 and v.indices[k - 1] >= id)) return error.InvalidSetting;
                dst.* = .{ .plan = c.terms[id].plan };
                n += 1;
            }
            try v.program.verify(a, &.{.{ .pins = b.pins, .settings = settings }}, c.dictionary, limits);
        }
        if (n != c.terms.len) return error.InvalidCount;
    }
};

pub fn compile(a: A, c: tasks.Terminal, cap: ram.Limits) !Batch {
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    const mem = arena.allocator();
    const order = try a.alloc(Row, c.terms.len);
    defer a.free(order);
    for (order, c.terms, 0..) |*r, v, i| r.* = .{ .power = v.exponent, .id = i };
    std.mem.sort(Row, order, {}, Row.less);
    var count: usize = 1;
    for (order, 0..) |r, i| if (i != 0 and r.power != order[i - 1].power) {
        count += 1;
    };
    const out = try mem.alloc(Bucket, count);
    var ready: usize = 0;
    errdefer for (out[0..ready]) |*x| x.program.deinit();
    var i: usize = 0;
    for (out) |*dst| {
        const exp = if (order.len == 0) 0 else order[i].power;
        const start = i;
        while (i < order.len and order[i].power == exp) i += 1;
        const ids = try mem.alloc(usize, i - start);
        const settings = try a.alloc(ram.Setting, i - start);
        defer a.free(settings);
        for (order[start..i], ids, settings) |r, *id, *s| {
            id.* = r.id;
            s.* = .{ .plan = c.terms[r.id].plan };
        }
        const p = try ram.Program.compile(a, &.{.{ .settings = settings, .pins = c.pins }}, c.dictionary, cap);
        dst.* = .{ .exponent = exp, .indices = ids, .program = p };
        ready += 1;
    }
    return .{ .arena = arena, .pins = c.pins, .buckets = out };
}

test "the empty sum still programs a zero block" {
    const a = t.allocator;
    var c = try tasks.compile(a, &.{}, .{ .pins = 2 });
    defer c.deinit();
    var b = try compile(a, c, .{});
    defer b.deinit();
    try b.verify(a, c, .{});
    const x = try b.descriptors(a, 1, &.{ 1, 0 });
    defer a.free(x);
    const layout = try ram.Descriptor.common(x);
    try t.expectEqual(2, layout.pins);
    var result = try b.contract(a, &.{ 0, 1 }, 1000);
    defer result.deinit();
    try t.expectEqual(0, result.paths);
    try t.expectEqual(0, result.value.signum());
}
