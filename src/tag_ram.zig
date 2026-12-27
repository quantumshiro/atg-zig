//! Check a signed machine path by nonswitchable tagged permutations.
//! Program and input words are first written to zero-initialized memory.
//! Four access slots per public time step suffice even for indirection.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const ram = @import("ram.zig");
const routing = @import("routing.zig");
const sort = @import("tag_sort.zig");
const Machine = ram.Machine;
const Access = routing.Access;

pub const Plan = struct {
    layout: sort.Layout,
    initialized: usize,
    word_bits: usize,

    pub fn init(a: A, m: Machine, tag: routing.Tag, cap: usize) !Plan {
        const img = try m.image(a);
        defer a.free(img);
        const slots = try math.mul(usize, 4, m.steps);
        const n = try math.add(usize, img.len, slots);
        const b: usize = m.bits;
        const s = sort.Shape{ .count = n, .key = 2 + 2 * b, .payload = 1 + 2 * b, .tag = tag };
        const l = try s.layout();
        if (try l.incidences() > cap) return error.CircuitLimit;
        return .{ .layout = l, .initialized = img.len, .word_bits = b };
    }

    // Key: inactive flag, address, access flag, clock.
    // Data: write flag, previous value, new value.
    fn write(p: Plan, row: []u1, access: bool, r: Access) !void {
        const b = p.word_bits;
        row[0] = 0;
        try sort.encode(row[1..][0..b], r.address);
        row[b + 1] = @intFromBool(access);
        try sort.encode(row[b + 2 ..][0..b], r.time);
        row[2 * b + 2] = @intFromBool(r.write);
        try sort.encode(row[2 * b + 3 ..][0..b], r.before);
        try sort.encode(row[3 * b + 3 ..][0..b], r.after);
    }

    pub fn input(p: Plan, a: A, m: Machine, trace: ram.Trace, cap: usize) ![]u1 {
        if (!std.meta.eql(p, try init(a, m, p.layout.shape.tag, cap))) return error.InvalidLayout;
        if (trace.accesses.len > p.layout.shape.count - p.initialized) return error.InvalidTrace;
        const img = try m.image(a);
        defer a.free(img);
        const bytes = try a.alloc(u1, p.layout.io_bits);
        errdefer a.free(bytes);
        const raw = p.layout.raw;
        @memset(bytes, 0);
        for (img, 0..) |value, i| try p.write(bytes[i * raw ..][0..raw], false, .{ .address = i, .time = i, .write = true, .before = 0, .after = value });
        for (trace.accesses, 0..) |r, i| {
            if (r.time != i or r.address >= 2 * m.code.len + m.capacity or (!r.write and r.before != r.after)) return error.InvalidTrace;
            try p.write(bytes[(p.initialized + i) * raw ..][0..raw], true, r);
        }
        for (p.initialized + trace.accesses.len..p.layout.shape.count) |i| bytes[i * raw] = 1;
        return bytes;
    }

    fn adjacent(p: Plan, ys: []const u1) !void {
        const b = p.word_bits;
        const raw = p.layout.raw;
        if (ys.len != p.layout.io_bits) return error.InvalidShape;
        var prior: ?[]const u1 = null;
        var inactive = false;
        for (0..p.layout.shape.count) |i| {
            const row = ys[i * raw ..][0..raw];
            if (row[0] != 0) {
                inactive = true;
                if (std.mem.indexOfScalar(u1, row[1..], 1) != null) return error.NonzeroPadding;
                continue;
            }
            if (inactive) return error.InvalidTrace;
            const read = row[2 * b + 3 ..][0..b];
            const data = row[3 * b + 3 ..][0..b];
            if (row[2 * b + 2] == 0 and !std.mem.eql(u1, read, data)) return error.UnmarkedWrite;
            if (prior) |prev| {
                if (std.mem.eql(u1, row[1..][0..b], prev[1..][0..b])) {
                    if (!std.mem.eql(u1, read, prev[3 * b + 3 ..][0..b])) return error.StaleRead;
                    prior = row;
                    continue;
                }
            }
            if (std.mem.indexOfScalar(u1, read, 1) != null) return error.BadInitialization;
            prior = row;
        }
    }
};

pub const Proof = struct {
    trace: ram.Trace,
    order: sort.Trace,

    pub fn deinit(q: *Proof) void {
        q.trace.deinit();
        q.order.deinit();
        q.* = undefined;
    }
    /// The guesses are the computation path. Addresses and sorted
    /// rows are auxiliary variables fixed uniquely by that path.
    pub fn check(q: Proof, a: A, m: Machine, guesses: []const u128, tag: routing.Tag, cap: usize) !i8 {
        const p = try Plan.init(a, m, tag, cap);
        if (!try m.checkProcessor(a, guesses, q.trace)) return error.InvalidTrace;
        const x = try p.input(a, m, q.trace, cap);
        defer a.free(x);
        try q.order.check(a, p.layout.shape, x, cap);
        try p.adjacent(q.order.output);
        return q.trace.sign;
    }
};

pub fn execute(a: A, m: Machine, guesses: []const u128, tag: routing.Tag, cap: usize) !?Proof {
    const p = try Plan.init(a, m, tag, cap);
    var q = try m.execute(a, guesses) orelse return null;
    errdefer q.deinit();
    const x = try p.input(a, m, q, cap);
    defer a.free(x);
    var order = try sort.Trace.issue(a, p.layout.shape, x, cap);
    errdefer order.deinit();
    try p.adjacent(order.output);
    return .{ .trace = q, .order = order };
}

const example = Machine{ .bits = 7, .capacity = 4, .steps = 8, .input = &.{ 2, 5 }, .code = &.{
    .{ .op = .guess },                 .{ .op = .store, .arg = 0, .indirect = true }, .{ .op = .less, .arg = 1 },
    .{ .op = .branch_zero, .arg = 7 }, .{ .op = .load, .arg = 2 },                    .{ .op = .sign },
    .{ .op = .accept },                .{ .op = .reject },
} };
const small = routing.Tag{ .height = 4, .width = 7 };
const cap_test = 2_000_000;

test "one sorted tagged trace per accepting path, including initialization and indirect writes" {
    const a = t.allocator;
    var guesses: [8]u128 = @splat(0);
    var total: i128 = 0;
    var paths: usize = 0;
    for (0..128) |i| {
        guesses[0] = i;
        var q = try execute(a, example, &guesses, small, cap_test) orelse continue;
        defer q.deinit();
        const sign = try q.check(a, example, &guesses, small, cap_test);
        try t.expect(try example.verify(a, &guesses, q.trace));
        paths += 1;
        total += sign;
        q.trace.sign = -sign;
        try t.expectError(error.InvalidTrace, q.check(a, example, &guesses, small, cap_test));
        q.trace.sign = sign;
        q.order.addresses[0] = q.order.addresses[1];
        try t.expectError(error.InvalidTag, q.check(a, example, &guesses, small, cap_test));
    }
    try t.expectEqual(5, paths);
    try t.expectEqual(1, total);
}

test "a memory forgery can pass the processor and have a correctly sorted witness" {
    const a = t.allocator;
    const m = Machine{ .bits = 6, .capacity = 2, .steps = 4, .input = &.{1}, .code = &.{ .{ .op = .load }, .{ .op = .sign }, .{ .op = .accept } } };
    const guesses = [_]u128{ 0, 0, 0, 0 };
    var q = (try execute(a, m, &guesses, small, cap_test)).?;
    defer q.deinit();
    try t.expectEqual(-1, try q.check(a, m, &guesses, small, cap_test));
    q.trace.accesses[2].before = 0;
    q.trace.accesses[2].after = 0;
    q.trace.sign = 1;
    try t.expect(try m.checkProcessor(a, &guesses, q.trace));
    const p = try Plan.init(a, m, small, cap_test);
    const input = try p.input(a, m, q.trace, cap_test);
    defer a.free(input);
    const forged = try sort.Trace.issue(a, p.layout.shape, input, cap_test);
    q.order.deinit();
    q.order = forged;
    try t.expectError(error.StaleRead, q.check(a, m, &guesses, small, cap_test));
}
