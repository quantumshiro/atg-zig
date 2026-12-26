//! Common ternary levels in §10, between the substitutions and the
//! bounded tasks. The number of allocated rows depends on occupied
//! exponents. A gap can be as large as the full i64 exponent range.
const std = @import("std");
const wide = @import("wide.zig");
const program = @import("program.zig");
const A = std.mem.Allocator;
const math = std.math;
const t = std.testing;
const Sum = wide.Sum;

fn digit(x: Sum, e: i64) i8 {
    const ds = x.digits.items;
    var l: usize = 0;
    var r = ds.len;
    while (l < r) {
        const m = l + (r - l) / 2;
        if (ds[m].exp < e) l = m + 1 else r = m;
    }
    const sign = x.signum();
    const occupied = l < ds.len and ds[l].exp == e;
    const borrow = l != 0 and ds[l - 1].sign != sign;
    return if (occupied != borrow) sign else 0;
}

/// Checked random access. Each answer is the sign times a bit of
/// the magnitude. Negative positions represent the fractional part.
pub fn read(x: Sum, e: i64) !i8 {
    try x.validate();
    return digit(x, e);
}

/// A validated, immutable view. The entries and all of their digits
/// must remain unchanged until the caller has finished with the view.
pub const Table = struct {
    entries: []const Sum,

    pub fn init(entries: []const Sum) !Table {
        if (entries.len == 0) return error.InvalidShape;
        for (entries) |x| try x.validate();
        return .{ .entries = entries };
    }

    /// Enforce the integer magnitude hypothesis |T(v)| < 2^levels.
    pub fn integer(entries: []const Sum, levels: u64) !Table {
        const table = try init(entries);
        for (entries) |x| {
            if (!x.divisible(0)) return error.NonIntegral;
            if (x.logFloor()) |e| if (e >= levels) return error.InsufficientLevels;
        }
        return table;
    }

    pub fn at(table: Table, index: usize, e: i64) !i8 {
        if (index >= table.entries.len) return error.InvalidIndex;
        return digit(table.entries[index], e);
    }

    pub fn fill(table: Table, e: i64, out: []i8) !void {
        if (out.len != table.entries.len) return error.InvalidShape;
        for (table.entries, out) |x, *v| v.* = digit(x, e);
    }
};

/// The nonempty half-open interval [lo,hi) represents a whole family
/// of identical tables. Its weight is the sum of their powers of two.
pub const Run = struct {
    lo: i64,
    hi: i128,

    pub fn weight(r: Run, a: A) !Sum {
        if (r.hi <= r.lo or r.hi > @as(i128, math.maxInt(i64)) + 1) return error.InvalidInterval;
        if (r.hi == @as(i128, r.lo) + 1) return Sum.fromAtom(a, .{ .m = 1, .exp = r.lo });
        var x = try Sum.fromAtom(a, .{ .m = -1, .exp = r.lo });
        errdefer x.deinit(a);
        try x.add(a, .{ .m = 1, .exp = math.cast(i64, r.hi) orelse return error.Overflow }, false);
        return x;
    }
};

pub const Limits = struct {
    /// Count all sparse digits, including signs that induce borrows.
    digits: usize,
    /// Storage for all retained ternary entries, including zeros.
    cells: usize,
};

/// Keeps a singleton at every occupied exponent, with at most one row
/// between neighbors. Empty planes never participate in a product.
pub const Expansion = struct {
    allocator: A,
    width: usize,
    runs: []const Run,
    data: []const i8,

    pub fn init(a: A, table: Table, limit: Limits) !Expansion {
        _ = try Table.init(table.entries);
        const width = table.entries.len;
        var n: usize = 0;
        for (table.entries) |x| {
            n = try math.add(usize, n, x.digits.items.len);
            if (n > limit.digits) return error.BudgetExceeded;
        }
        const points = try a.alloc(i128, try math.mul(usize, 2, n));
        defer a.free(points);
        var k: usize = 0;
        for (table.entries) |x| for (x.digits.items) |d| {
            points[k] = d.exp;
            points[k + 1] = @as(i128, d.exp) + 1;
            k += 2;
        };
        std.mem.sort(i128, points, {}, std.sort.asc(i128));
        var runs: std.ArrayList(Run) = .empty;
        defer runs.deinit(a);
        var data: std.ArrayList(i8) = .empty;
        defer data.deinit(a);
        for (points, 0..) |hi, j| {
            if (j == 0 or hi == points[j - 1]) continue;
            const lo: i64 = @intCast(points[j - 1]);
            for (table.entries) |x| {
                if (digit(x, lo) != 0) break;
            } else continue;
            if (width > limit.cells - data.items.len) return error.BudgetExceeded;
            try runs.append(a, .{ .lo = lo, .hi = hi });
            try table.fill(lo, try data.addManyAsSlice(a, width));
        }
        const intervals = try runs.toOwnedSlice(a);
        errdefer a.free(intervals);
        return .{ .allocator = a, .width = width, .runs = intervals, .data = try data.toOwnedSlice(a) };
    }

    pub fn deinit(x: *Expansion) void {
        x.allocator.free(x.runs);
        x.allocator.free(x.data);
        x.* = undefined;
    }

    pub fn plane(x: Expansion, i: usize) ![]const i8 {
        if (x.width == 0 or x.data.len != try math.mul(usize, x.width, x.runs.len)) return error.InvalidShape;
        if (i >= x.runs.len) return error.InvalidIndex;
        return x.data[i * x.width ..][0..x.width];
    }

    /// Compare all breakpoints as well as all retained coefficients.
    /// In particular a forged omission or insertion is detected.
    pub fn verify(x: Expansion, table: Table, limit: Limits) !void {
        var expected = try init(x.allocator, table, limit);
        defer expected.deinit();
        if (x.width != expected.width or x.runs.len != expected.runs.len or
            !std.mem.eql(i8, x.data, expected.data)) return error.InconsistentExpansion;
        for (x.runs, expected.runs) |r, e| {
            if (r.lo != e.lo or r.hi != e.hi) return error.InconsistentExpansion;
        }
    }

    pub fn recover(x: Expansion, a: A, i: usize) !Sum {
        if (i >= x.width) return error.InvalidIndex;
        var z = Sum{};
        errdefer z.deinit(a);
        for (x.runs, 0..) |r, j| {
            const v = (try x.plane(j))[i];
            if (v == 0) continue;
            if (v != -1 and v != 1) return error.InvalidDigit;
            var w = try r.weight(a);
            defer w.deinit(a);
            try z.append(a, w, v < 0);
        }
        return z;
    }
};

pub const Site = struct {
    ids: []const usize,
    table: Table,
    fn gate(s: Site, e: i64) !program.Gate {
        var data: [8]i8 = undefined;
        if (s.ids.len > 3 or s.table.entries.len != @as(usize, 1) << @intCast(s.ids.len)) return error.InvalidGate;
        const slice = data[0..s.table.entries.len];
        try s.table.fill(e, slice);
        return program.Gate.init(s.ids, slice);
    }
};

/// The exponent stays separate, even if it is too large for a wide.Sum.
pub const Choice = struct {
    gates: []const program.Gate,
    exponent: i128,
    pub fn deinit(x: *Choice, a: A) void {
        a.free(x.gates);
        x.* = undefined;
    }
};

pub fn select(a: A, sites: []const Site, levels: []const i64) !Choice {
    if (sites.len != levels.len) return error.InvalidShape;
    const gates = try a.alloc(program.Gate, sites.len);
    errdefer a.free(gates);
    var e: i128 = 0;
    for (sites, levels, gates) |s, l, *g| {
        _ = try Table.init(s.table.entries);
        g.* = try s.gate(l);
        e = try math.add(i128, e, l);
    }
    return .{ .gates = gates, .exponent = e };
}

pub const Budget = struct {
    storage: Limits,
    terms: usize,
    /// Contraction scalar additions and multiplications, including the
    /// products of run weights and the final weighted accumulation.
    operations: u128,
};

/// Trivalent wiring with arbitrary sparse dyadic tables. All runs are
/// owned by the product. Only the original wire identifiers are borrowed.
pub const Product = struct {
    allocator: A,
    bits: usize,
    pins: []const usize,
    links: []const []const usize,
    tables: []Expansion,
    terms: usize,

    pub fn init(a: A, bits: usize, pins: []const usize, sites: []const Site, budget: Budget) !Product {
        const links = try a.alloc([]const usize, sites.len);
        errdefer a.free(links);
        const skeleton = try a.alloc(program.Gate, sites.len);
        defer a.free(skeleton);
        var zero = false;
        for (sites, links, skeleton) |s, *ids, *g| {
            _ = try Table.init(s.table.entries);
            ids.* = s.ids;
            g.* = try s.gate(0);
            for (s.table.entries) |v| {
                if (v.signum() != 0) break;
            } else zero = true;
        }
        try (program.Program{ .bits = bits, .pins = pins, .gates = skeleton }).validate(a);
        const tables = try a.alloc(Expansion, sites.len);
        var done: usize = 0;
        errdefer {
            for (tables[0..done]) |*x| x.deinit();
            a.free(tables);
        }
        var terms: usize = if (zero) 0 else 1;
        var left = budget.storage;
        for (sites, tables) |s, *x| {
            x.* = try Expansion.init(a, s.table, left);
            done += 1;
            for (s.table.entries) |v| left.digits -= v.digits.items.len;
            left.cells -= x.data.len;
            if (!zero) {
                if (terms > budget.terms / x.runs.len) return error.BudgetExceeded;
                terms *= x.runs.len;
            }
        }
        if (terms > budget.terms) return error.BudgetExceeded;
        return .{ .allocator = a, .bits = bits, .pins = pins, .links = links, .tables = tables, .terms = terms };
    }
    pub fn deinit(x: *Product) void {
        for (x.tables) |*e| e.deinit();
        x.allocator.free(x.tables);
        x.allocator.free(x.links);
        x.* = undefined;
    }

    /// Visit one mixed-radix combination. Gate storage is caller-owned.
    /// The returned weight belongs to the caller.
    pub fn materialize(x: Product, a: A, index: usize, gates: []program.Gate) !Sum {
        if (index >= x.terms) return error.InvalidIndex;
        if (gates.len != x.tables.len or x.links.len != gates.len) return error.InvalidShape;
        var z = try Sum.fromAtom(a, .{ .m = 1, .exp = 0 });
        errdefer z.deinit(a);
        var k = index;
        for (x.tables, x.links, gates) |table, ids, *g| {
            if (table.runs.len == 0) return error.InvalidIndex;
            const j = k % table.runs.len;
            k /= table.runs.len;
            g.* = try program.Gate.init(ids, try table.plane(j));
            var w = try table.runs[j].weight(a);
            defer w.deinit(a);
            const next = try z.mul(a, w);
            z.deinit(a);
            z = next;
        }
        if (k != 0) return error.InvalidIndex;
        return z;
    }

    pub fn contractWide(x: Product, a: A, remaining: *u128) !wide.Tensor {
        const nout = @as(usize, 1) << (math.cast(std.math.Log2Int(usize), x.pins.len) orelse return error.Overflow);
        const overhead = try math.add(u128, x.tables.len, 2 * @as(u128, nout));
        if (x.terms != 0 and overhead > remaining.* / x.terms) return error.OperationBudgetExceeded;
        const dims = try a.alloc(usize, x.pins.len);
        defer a.free(dims);
        @memset(dims, 2);
        var out = try wide.Tensor.init(a, dims);
        errdefer out.deinit();
        const gates = try a.alloc(program.Gate, x.tables.len);
        defer a.free(gates);
        const p = program.Program{ .bits = x.bits, .pins = x.pins, .gates = gates };
        for (0..x.terms) |k| {
            if (remaining.* < overhead) return error.OperationBudgetExceeded;
            remaining.* -= overhead;
            var w = try x.materialize(a, k, gates);
            defer w.deinit(a);
            var y = try p.contractWideBudget(a, false, remaining);
            defer y.deinit();
            for (y.data, out.data) |v, *z| {
                var term = try w.mul(a, v);
                defer term.deinit(a);
                try z.append(a, term, false);
            }
        }
        return out;
    }
};

pub fn contract(a: A, bits: usize, pins: []const usize, sites: []const Site, budget: Budget) !wide.Tensor {
    var x = try Product.init(a, bits, pins, sites, budget);
    defer x.deinit();
    var left = budget.operations;
    return x.contractWide(a, &left);
}

const test_budget = Budget{ .storage = .{ .digits = 50, .cells = 100 }, .terms = 100, .operations = 4000 };

test "all six-position signed supports agree with native magnitude bits" {
    const a = t.allocator;
    for (0..729) |n| {
        var x = Sum{};
        defer x.deinit(a);
        var k = n;
        var value: i16 = 0;
        for (0..6) |j| {
            const v = @as(i8, @intCast(k % 3)) - 1;
            k /= 3;
            value += @as(i16, v) << @intCast(j);
            try x.add(a, .{ .m = v, .exp = @as(i64, @intCast(j)) - 3 }, false);
        }
        const table = try Table.init(&.{x});
        for (0..8) |i| {
            const e = @as(i64, @intCast(i)) - 4;
            const expected: i8 = if (i == 0 or @abs(value) & (@as(u16, 1) << @intCast(i - 1)) == 0) 0 else if (value < 0) -1 else 1;
            try t.expectEqual(expected, try table.at(0, e));
        }
        var y = try Expansion.init(a, table, test_budget.storage);
        defer y.deinit();
        var z = try y.recover(a, 0);
        defer z.deinit(a);
        try t.expect(try x.eql(a, z));
    }
}

test "nonzero gaps of a trillion positions and complete i64 range" {
    const a = t.allocator;
    for ([_][2]i64{ .{ 0, 1_000_000_000_000 }, .{ math.minInt(i64), math.maxInt(i64) } }) |bounds| {
        const l = bounds[0];
        const h = bounds[1];
        var x = try Sum.fromAtom(a, .{ .m = 1, .exp = l });
        defer x.deinit(a);
        try x.add(a, .{ .m = -1, .exp = h }, false);
        var y = try Sum.fromAtom(a, .{ .m = 1, .exp = h });
        defer y.deinit(a);
        const input = [_]Sum{ x, y, .{} };
        const table = try Table.init(&input);
        if (l < 0) {
            try t.expectError(error.NonIntegral, Table.integer(&input, math.maxInt(u64)));
        } else {
            _ = try Table.integer(&.{x}, @intCast(h));
            try t.expectError(error.InsufficientLevels, Table.integer(&input, @intCast(h)));
        }
        try t.expectEqual(-1, try read(x, h - 1));
        try t.expectEqual(0, try read(x, h));
        var e = try Expansion.init(a, table, .{ .digits = 3, .cells = 9 });
        defer e.deinit();
        try t.expectEqual(3, e.runs.len);
        try t.expectEqual(@as(i128, h) + 1, e.runs[2].hi);
        try t.expectEqualSlices(i8, &.{ -1, 0, 0 }, try e.plane(1));
        try t.expectEqualSlices(i8, &.{ 0, 1, 0 }, try e.plane(2));
        for (input, 0..) |s, i| {
            var v = try e.recover(a, i);
            defer v.deinit(a);
            try t.expect(try s.eql(a, v));
        }
        try e.verify(table, test_budget.storage);
        var forged = e;
        forged.runs = e.runs[0..2];
        try t.expectError(error.InconsistentExpansion, forged.verify(table, test_budget.storage));
        try t.expectError(error.BudgetExceeded, Expansion.init(a, table, .{ .digits = 3, .cells = 8 }));
    }
}

fn checkProduct(a: A) !void {
    var v: [6]Sum = @splat(.{});
    defer for (&v) |*x| x.deinit(a);
    for (&v, [_]i64{ 3, -5, 0, 8, -2, 7 }) |*x, y| x.* = try Sum.fromInt(a, y);
    const sites = [_]Site{
        .{ .ids = &.{ 0, 1 }, .table = try Table.integer(v[0..4], 4) },
        .{ .ids = &.{1}, .table = try Table.integer(v[4..], 3) },
    };
    var c = try select(a, &sites, &.{ 2, 1 });
    defer c.deinit(a);
    try t.expectEqual(3, c.exponent);
    try t.expectEqualSlices(i8, &.{ 0, -1, 0, 0 }, c.gates[0].data[0..4]);
    try t.expectEqualSlices(i8, &.{ -1, 1 }, c.gates[1].data[0..2]);
    var p = try Product.init(a, 2, &.{0}, &sites, test_budget);
    defer p.deinit();
    try t.expectEqual(12, p.terms);
    var fuel = test_budget.operations;
    var y = try p.contractWide(a, &fuel);
    defer y.deinit();
    try t.expect(fuel < test_budget.operations);
    for (y.data, [_]i64{ -41, 56 }) |z, n| {
        var expected = try Sum.fromInt(a, n);
        defer expected.deinit(a);
        try t.expect(try expected.eql(a, z));
    }
}

test "one level per local table, outer exponent, signed contraction and allocation failures" {
    try checkProduct(t.allocator);
    try t.checkAllAllocationFailures(t.allocator, checkProduct, .{});
}

test "degenerate products and hard operation budgets" {
    const a = t.allocator;
    var empty = try contract(a, 1, &.{}, &.{}, test_budget);
    defer empty.deinit();
    try t.expectEqual(1, empty.data[0].logFloor().?);
    const zero = [_]Site{.{ .ids = &.{}, .table = try Table.integer(&.{.{}}, 0) }};
    var tiny = test_budget;
    tiny.terms = 0;
    tiny.operations = 0;
    var z = try contract(a, 1, &.{0}, &zero, tiny);
    defer z.deinit();
    try t.expectEqual(2, z.data.len);
    for (z.data) |s| try t.expectEqual(0, s.signum());
    try t.expectError(error.BudgetExceeded, contract(a, 1, &.{}, &.{}, tiny));
    tiny.terms = 1;
    try t.expectError(error.OperationBudgetExceeded, contract(a, 1, &.{}, &.{}, tiny));
}
