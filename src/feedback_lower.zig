//! A trivalent task for one Boolean table. Copy trees keep every input
//! incidence at one and every internal incidence at two. Each satisfying
//! input has exactly one accepting assignment of the extra variables.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const pg = @import("program.zig");
const reports = @import("feedback_report.zig");
const factor = @import("feedback_factor.zig");

const Source = struct { wire: usize, uses: usize = 0 };

const Wiring = struct {
    a: A,
    pins: usize,
    bits: usize,
    inputs: []Source,
    gates: std.ArrayList(pg.Gate) = .empty,
    cap: usize,

    fn gate(w: *Wiring, g: pg.Gate) !void {
        if (w.gates.items.len >= w.cap) return error.GateLimit;
        try w.gates.append(w.a, g);
    }

    fn id(w: Wiring, field: factor.Ref) usize {
        return switch (field) {
            .rail => |j| j,
            .private => |j| w.pins + j,
            else => unreachable,
        };
    }

    fn use(w: *Wiring, field: factor.Ref) !usize {
        const src = &w.inputs[w.id(field)];
        src.uses -= 1;
        if (src.uses == 0) return src.wire;
        const branch = w.bits;
        w.bits = try math.add(usize, w.bits, 2);
        try w.gate(.copy(src.wire, branch, branch + 1));
        src.wire = branch + 1;
        return branch;
    }
};

/// Clone the lowered program into mem, a caller-owned arena. Scratch
/// storage can be released as soon as each candidate is complete.
pub fn build(a: A, mem: A, truth: reports.Truth, limits: reports.Limits, cap: usize) !pg.Program {
    const n = truth.rails;
    const data = truth.values;
    if (n >= @bitSizeOf(usize) or data.len != @as(usize, 1) << @intCast(n)) return error.InvalidShape;
    if (data.len > limits.observations) return error.ObservationLimit;
    if (cap == 0) return error.GateLimit;
    const pins = try mem.alloc(usize, n);
    for (pins, 0..) |*p, i| p.* = i;
    // A single small table needs no hidden variables, even if the input
    // has many pins that do not change the selected digit.
    var active: [3]usize = undefined;
    var used: usize = 0;
    for (0..n) |i| {
        const mask = @as(usize, 1) << @intCast(n - 1 - i);
        for (data, 0..) |v, k| {
            if (k & mask != 0 or v == data[k | mask]) continue;
            if (used < 3) active[used] = i;
            used += 1;
            break;
        }
        if (used > 3) break;
    }
    if (used <= 3) {
        var table: [8]i8 = undefined;
        const len = @as(usize, 1) << @intCast(used);
        for (table[0..len], 0..) |*v, k| {
            var x: usize = 0;
            for (active[0..used], 0..) |p, j| x |= ((k >> @intCast(used - 1 - j)) & 1) << @intCast(n - 1 - p);
            v.* = data[x];
        }
        const one = try mem.alloc(pg.Gate, 1);
        one[0] = try pg.Gate.init(active[0..used], table[0..len]);
        return .{ .bits = n, .pins = pins, .gates = one };
    }
    const checks = try reports.boolean(a, truth, limits);
    defer a.free(checks);
    const gates = checks[0 .. checks.len - 1];
    const last = checks[gates.len];
    const size = try math.add(usize, n, gates.len);
    const sources = try a.alloc(Source, size);
    defer a.free(sources);
    for (sources, 0..) |*s, i| s.* = .{ .wire = i };
    var w = Wiring{ .a = a, .pins = n, .bits = size, .inputs = sources, .cap = cap };
    defer w.gates.deinit(a);
    for (gates) |g| for (g.fields[0..2]) |f| {
        sources[w.id(f)].uses += 1;
    };
    const answer = last.fields[2];
    if (answer != .zero) sources[w.id(answer)].uses += 1;
    for (gates, 0..) |g, i| {
        const x = try w.use(g.fields[0]);
        const y = try w.use(g.fields[1]);
        try w.gate(try pg.Gate.init(&.{ x, y, n + i }, &g.table));
    }
    if (answer == .zero) {
        try w.gate(try pg.Gate.init(&.{}, last.table[0..1]));
    } else {
        try w.gate(try pg.Gate.init(&.{try w.use(answer)}, last.table[0..2]));
    }
    const p = pg.Program{ .bits = w.bits, .pins = pins, .gates = try mem.dupe(pg.Gate, w.gates.items) };
    try p.validate(a);
    return p;
}

test "lower four-variable Boolean tables with shared inputs and unique private assignments" {
    const t = std.testing;
    const a = t.allocator;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    for ([_]u16{ 0, 0xffff, 0x8000, 0x1248, 0x6996, 0x9696, 0x39b5 }) |pattern| {
        var data: [16]u1 = undefined;
        for (&data, 0..) |*v, i| v.* = @truncate(pattern >> @intCast(i));
        const graph = try build(a, arena.allocator(), .{ .rails = 4, .values = &data }, .{}, 1000);
        var values = try graph.contractWide(a, true, 1_000_000);
        defer values.deinit();
        for (values.data, data) |entry, bit| {
            var expected = try @import("wide.zig").Sum.fromInt(a, bit);
            defer expected.deinit(a);
            try t.expect(try expected.eql(a, entry));
        }
    }
}

/// Partition the input by a prefix of the essential variables. The
/// suffix has at most three arguments. Distinct prefixes cannot both
/// contribute, so the sum preserves the Boolean value and multiplicity.
pub fn cover(a: A, mem: A, truth: reports.Truth, limit: usize, gates: usize) ![]const pg.Program {
    return partition(a, mem, truth, limit, gates, 3);
}

/// One conjunction of unary gates per accepting word on the relevant
/// pins. Constant one has one empty conjunction. Zero has none.
pub fn words(a: A, mem: A, truth: reports.Truth, limit: usize, gates: usize) ![]const pg.Program {
    return partition(a, mem, truth, limit, gates, 0);
}

fn partition(a: A, mem: A, truth: reports.Truth, limit: usize, gates: usize, comptime tail: u2) ![]const pg.Program {
    const n = truth.rails;
    if (n >= @bitSizeOf(usize) or truth.values.len != @as(usize, 1) << @intCast(n)) return error.InvalidShape;
    var active: [@bitSizeOf(usize)]usize = undefined;
    var used: usize = 0;
    for (0..n) |i| {
        const mask = @as(usize, 1) << @intCast(n - 1 - i);
        for (truth.values, 0..) |v, k| {
            if (k & mask != 0 or v == truth.values[k | mask]) continue;
            active[used] = i;
            used += 1;
            break;
        }
    }
    const prefix = used -| tail;
    const gate_count = prefix + @as(usize, @intFromBool(tail != 0));
    const pins = try mem.alloc(usize, n);
    for (pins, 0..) |*p, i| p.* = i;
    var list: std.ArrayList(pg.Program) = .empty;
    defer list.deinit(a);
    const suffix = @as(usize, 1) << @intCast(used - prefix);
    for (0..@as(usize, 1) << @intCast(prefix)) |i| {
        var table: [8]i8 = undefined;
        for (table[0..suffix], 0..) |*v, j| {
            var point: usize = 0;
            for (active[0..used], 0..) |p, k|
                point |= (((i * suffix + j) >> @intCast(used - k - 1)) & 1) << @intCast(n - 1 - p);
            v.* = truth.values[point];
        }
        if (std.mem.indexOfScalar(i8, table[0..suffix], 1) == null) continue;
        if (list.items.len >= limit) return error.SettingLimit;
        if (gate_count != 0 and list.items.len >= gates / gate_count) return error.GateLimit;
        const row = try mem.alloc(pg.Gate, gate_count);
        for (row[0..prefix], 0..) |*g, k|
            g.* = .pin(active[k], @truncate(i >> @intCast(prefix - 1 - k)));
        if (tail != 0) row[prefix] = try pg.Gate.init(active[prefix..used], table[0..suffix]);
        try list.append(a, .{ .bits = n, .pins = pins, .gates = row });
    }
    return try mem.dupe(pg.Program, list.items);
}

test "disjoint cover preserves each truth value and ignores inactive coordinates" {
    const t = std.testing;
    const a = t.allocator;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var data: [64]u1 = undefined;
    for (&data, 0..) |*v, i| v.* = @truncate(@popCount(i & 0b101101));
    const tasks = try cover(a, arena.allocator(), .{ .rails = 6, .values = &data }, 2, 4);
    try t.expectEqual(2, tasks.len);
    var sum = [_]i128{0} ** 64;
    for (tasks) |p| {
        try t.expectEqual(p.pins.len, p.bits);
        var z = try p.contract(a, true);
        defer z.deinit();
        for (&sum, z.data) |*x, v| x.* += v;
    }
    for (sum, data) |x, v| try t.expectEqual(@as(i128, v), x);
}

test "word matching handles constant tables, cap boundaries and source parity" {
    const t = std.testing;
    const a = t.allocator;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const mem = arena.allocator();
    const empty = try words(a, mem, .{ .rails = 0, .values = &.{0} }, 0, 0);
    try t.expectEqual(0, empty.len);
    const unit = try words(a, mem, .{ .rails = 0, .values = &.{1} }, 1, 0);
    try t.expectEqual(1, unit.len);
    try t.expectEqual(0, unit[0].gates.len);
    const parity = reports.Truth{ .rails = 3, .values = &.{ 0, 1, 1, 0, 1, 0, 0, 1 } };
    try t.expectError(error.SettingLimit, words(a, mem, parity, 3, 12));
    try t.expectError(error.GateLimit, words(a, mem, parity, 4, 11));
    const settings = try words(a, mem, parity, 4, 12);
    try t.expectEqual(4, settings.len);
    var sums = [_]i128{0} ** 8;
    for (settings) |p| {
        try t.expectEqual(3, p.gates.len);
        for (p.gates) |g| try t.expectEqual(1, g.arity);
        var r = try p.contract(a, true);
        defer r.deinit();
        for (r.data, &sums) |x, *out| out.* += x;
    }
    for (sums, parity.values) |v, bit| try t.expectEqual(@as(i128, bit), v);
}
