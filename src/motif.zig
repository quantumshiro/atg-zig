//! Checked local maps, ordered selectors, counted terms and contraction
//! of one six-point substitution (Section 10.2).
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const Sum = @import("wide.zig").Sum;
const truth = @import("task_truth.zig");
const hist = @import("histogram.zig");
const book = @import("motif_book.zig");
const local = @import("motif_local.zig");
pub const Book = book.Book;
pub const Definition = book.Definition;
pub const Term = book.Term;
pub const Dense = book.Dense;
pub const Via = book.Via;
pub const Limits = book.Limits;
pub const routed = book.routed;
pub const automatic = book.automatic;
pub const Occurrence = local.Occurrence;
pub const Options = local.Options;
pub const LocalLimits = local.Limits;
pub const Profile = @import("motif_profiles.zig").Profile;
pub const search = @import("motif_search.zig");

pub const Ends = struct {
    /// Demand bits at A,B,C,D respectively. Opposite ends must have
    /// equal lengths but need not have equal values.
    a: []const u1,
    b: []const u1,
    c: []const u1,
    d: []const u1,

    pub fn actual(x: Ends) ![2]usize {
        if (x.a.len != x.b.len or x.c.len != x.d.len) return error.InvalidShape;
        return .{ x.a.len, x.c.len };
    }

    pub fn expected(x: Ends) i8 {
        return @intFromBool(std.mem.eql(u1, x.a, x.b) and std.mem.eql(u1, x.c, x.d));
    }
};

pub const Replay = struct {
    /// A complete assignment chooses an ordered selector and all the
    /// payload bits. Inconsistent selector words always give zero.
    assignments: usize,
    surviving: usize,
    value: i128,
    work: u128,
};

/// Evaluate all six compiled trees. Never allocate an array with a
/// coordinate per possible string on a whole selector port.
pub fn contract(a: A, o: Occurrence, x: Ends, max_work: u128) !Replay {
    if (!std.meta.eql(o.actual, try x.actual())) return error.InvalidShape;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const mem = arena.allocator();
    var payload: usize = 0;
    for (o.widths) |w| payload = try math.add(usize, payload, w - o.selector);
    const count = try book.power(payload);
    const visits = try math.mul(usize, count, o.orders.len);
    const args = [_][]const u1{ x.a, x.b, x.c, x.d, &.{}, &.{} };
    var sites: [6]truth.Recipe = undefined;
    var shapes: [6]local.Shape = undefined;
    var fields: [6][]u1 = undefined;
    var price: u128 = 0;
    var made: usize = 0;
    defer for (sites[0..made]) |*p| p.deinit();
    for (&sites, &shapes, &fields, args, 0..) |*site, *shape, *bits, demand, role| {
        shape.* = try o.shape(role, .{});
        site.* = try o.compile(a, role, .{});
        made += 1;
        price = try math.add(u128, price, try math.add(u128, site.prepared.cost(), shape.inputs));
        bits.* = try mem.alloc(u1, shape.inputs);
        @memcpy(bits.*[0..shape.demand], demand);
    }
    if (price > max_work / visits) return error.OperationBudgetExceeded;
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    var result = Replay{ .assignments = visits, .surviving = 0, .value = 0, .work = price * visits };
    for (o.orders) |order| {
        for (fields, shapes) |bits, shape| for (shape.first) |start| {
            if (start) |i| @memcpy(bits[i..][0..o.selector], order.code);
        };
        for (0..count) |assignment| {
            var product: i8 = 1;
            for (sites, shapes, fields) |site, shape, bits| {
                var offset: usize = 0;
                for (shape.payload, o.widths) |start, width| {
                    const n = width - o.selector;
                    if (start) |i| for (bits[i..][0..n], 0..) |*v, j| {
                        v.* = @truncate(assignment >> @intCast(offset + j));
                    };
                    offset += n;
                }
                _ = scratch.reset(.retain_capacity);
                product *= try site.prepared.evaluate(scratch.allocator(), bits);
            }
            result.value += product;
            result.surviving += @abs(product);
        }
    }
    return result;
}

pub const Budget = struct {
    profiles: usize = 4096,
    lookup: LocalLimits = .{},
    work: u128 = 1 << 30,
    high: usize = math.maxInt(usize),
    low: usize = math.maxInt(usize),
};

pub const Result = struct {
    allocator: A,
    profiles: usize,
    orders: usize = 0,
    kept_profiles: usize = 0,
    assignments: usize = 0,
    surviving: usize = 0,
    kept_surviving: usize = 0,
    work: u128 = 0,
    full: Sum = .{},
    kept: Sum = .{},
    discarded: Sum = .{},

    pub fn deinit(r: *Result) void {
        r.full.deinit(r.allocator);
        r.kept.deinit(r.allocator);
        r.discarded.deinit(r.allocator);
        r.* = undefined;
    }
};

/// Check one complete demand entry after summing every profile. A cutoff
/// also reports the retained and omitted sums separately. This alone is
/// not an error estimate after an exterior linear map.
pub fn replay(a: A, b: Book, x: Ends, limits: Budget) !Result {
    const widths = try x.actual();
    const p = try Profile.find(a, b, widths);
    if (p.size > limits.profiles) return error.ProfileLimit;
    var out = Result{ .allocator = a, .profiles = p.size };
    errdefer out.deinit();
    if (p.index) |idx| {
        const counts = try a.alloc(usize, p.types);
        defer a.free(counts);
        for (0..p.size) |i| {
            try p.unrank(i, counts);
            var h = try hist.Histogram.init(a, b.menu.entries[idx].catalog, counts);
            defer h.deinit();
            var o = try Occurrence.init(a, b, idx, widths, counts, limits.lookup);
            defer o.deinit();
            const result = try contract(a, o, x, limits.work - out.work);
            out.orders = try math.add(usize, out.orders, o.orders.len);
            out.assignments = try math.add(usize, out.assignments, result.assignments);
            out.surviving = try math.add(usize, out.surviving, result.surviving);
            out.work += result.work;
            var sum = try Sum.fromInt(a, result.value);
            defer sum.deinit(a);
            try out.full.appendShifted(a, sum, h.exponent, false);
            if (h.high <= limits.high and h.low <= limits.low) {
                out.kept_profiles += 1;
                out.kept_surviving += result.surviving;
                try out.kept.appendShifted(a, sum, h.exponent, false);
            } else try out.discarded.appendShifted(a, sum, h.exponent, false);
        }
        if (out.orders != try math.powi(usize, p.types, p.copies)) return error.IncompleteOrders;
    } else {
        out.orders = 1;
        out.kept_profiles = 1;
        out.assignments = 1;
        out.surviving = 1;
        out.kept_surviving = 1;
        out.full = try Sum.fromInt(a, @as(i8, 1));
        out.kept = try Sum.fromInt(a, @as(i8, 1));
    }
    var target = try Sum.fromInt(a, x.expected());
    defer target.deinit(a);
    if (!try target.eql(a, out.full)) return error.IncorrectIdentity;
    try target.append(a, out.discarded, true);
    if (!try target.eql(a, out.kept)) return error.IncorrectRetainedValue;
    return out;
}

test "two copies and three profiles restore every original AB entry" {
    const a = t.allocator;
    var k = routed(.{ 1, 0 }, .m);
    k.exponent = -1;
    var b = try Book.init(a, 1, 1, &.{.{ .direction = .{ 1, 0 }, .terms = &.{ k, k } }}, .{});
    defer b.deinit();
    for (0..4) |i| {
        const x = Ends{ .a = &.{@truncate(i / 2)}, .b = &.{@truncate(i)}, .c = &.{}, .d = &.{} };
        var r = try replay(a, b, x, .{});
        defer r.deinit();
        try t.expectEqual(3, r.profiles);
        try t.expectEqual(4, r.orders);
        try t.expectEqual(64, r.assignments);
        try t.expectEqual(if (i == 0 or i == 3) @as(usize, 4) else 0, r.surviving);
        try t.expectEqual(x.expected(), r.kept.signum());
        try t.expectEqual(0, r.discarded.signum());
        try t.expectError(error.OperationBudgetExceeded, replay(a, b, x, .{ .work = r.work - 1 }));
        try t.expectError(error.ProfileLimit, replay(a, b, x, .{ .profiles = 2 }));
    }
}

test "empty demand contributes a single unit even with an empty menu" {
    const a = t.allocator;
    var b = try Book.init(a, 1, 1, &.{}, .{});
    defer b.deinit();
    var r = try replay(a, b, .{ .a = &.{}, .b = &.{}, .c = &.{}, .d = &.{} }, .{});
    defer r.deinit();
    try t.expectEqual(1, r.full.signum());
    try t.expectEqual(1, r.assignments);
    try t.expectError(error.InvalidShape, replay(a, b, .{ .a = &.{1}, .b = &.{}, .c = &.{}, .d = &.{} }, .{}));
}
test {
    _ = search;
}

test "both kinds of omitted corrections can be read back from compiled recipes" {
    const a = t.allocator;
    var map: [64]i8 = undefined;
    for (&map, 0..) |*v, i| v.* = @intFromBool(if (i / 32 == i % 2) (i / 2) % 16 < 3 else i >= 32);
    const eq: []const i8 = &.{ 1, 0, 0, 1 };
    const row = search.Candidate{ .width = 1, .widths = .{ 4, 0, 1, 0, 0, 0, 0, 1 }, .local = .{ &@as([16]i8, @splat(1)), &.{1}, &map, eq, eq, &.{1} } };
    const p = search.Problem{ .direction = .{ 0, 1 }, .candidates = &.{row}, .budget = .{ .width = 1, .high = 1, .low = 1, .extra = 2, .selector_bits = 1 } };
    var b = try search.solve(a, 1, 1, &.{p}, .{});
    defer b.deinit();
    for (0..4) |i| {
        const x = Ends{ .a = &.{}, .b = &.{}, .c = &.{@truncate(i / 2)}, .d = &.{@truncate(i)} };
        var r = try replay(a, b, x, .{ .high = 0, .low = 0 });
        defer r.deinit();
        try t.expectEqual(6, r.profiles);
        try t.expectEqual(2, r.kept_profiles);
        var expected = try Sum.fromAtom(a, .{ .m = ([_]i128{ 9, 0, 48, 9 })[i], .exp = -3 });
        defer expected.deinit(a);
        try t.expect(try expected.eql(a, r.kept));
        try t.expectEqual(x.expected(), r.full.signum());
        try t.expectEqual(if (i == 1) @as(i8, 0) else -1, r.discarded.signum());
    }
}
