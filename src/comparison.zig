//! Quantitative equivalence between short tests and a two-error combination
//! on a controlled family of integral tensor restrictions (§5, Comparison.lean).
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const Matrix = @import("matrix.zig").Matrix;
const Tensor = @import("tensor.zig").Tensor;
const D = @import("algebra.zig").Dyadic;
const Maps = @import("restriction.zig").Maps;
const wide = @import("wide.zig");
const template = @import("template.zig");
const layout = @import("layout.zig");

fn logCeil(x: u128) u32 {
    return if (x < 2) 0 else 128 - @as(u32, @clz(x - 1));
}

pub const Bounds = struct {
    /// p = ceil(log₂(number of entries)), with p=0 for the empty layout.
    dimension_bits: u32,
    /// r and q bound magnitudes of integral target and restriction entries.
    target_bits: u32,
    term_bits: u32,

    pub const Transfer = struct { denominator: u64, test_bits: u64 };
    /// Given a test at the returned number of bits, the combination exists
    /// with height ≤ denominator and errors at precision k.
    pub fn transfer(self: Bounds, k: u64) !Transfer {
        const d = try math.add(u64, 3 * @as(u64, self.dimension_bits) + self.term_bits + 1, k);
        return .{ .denominator = d, .test_bits = try math.add(u64, d, k) };
    }
    /// Precision sufficient to imply the short-vector test at h bits.
    pub fn required(self: Bounds, h: u64) !u64 {
        const fixed = 2 * @as(u64, self.dimension_bits) + self.target_bits + 1;
        return math.add(u64, fixed, try math.mul(u64, h, 2));
    }
    /// null means that even h=0 does not follow from this estimate.
    pub fn guaranteed(self: Bounds, k: u64) ?u64 {
        const fixed = 2 * @as(u64, self.dimension_bits) + self.target_bits + 1;
        return if (k < fixed) null else (k - fixed) / 2;
    }
};

/// Each row is one flattened restriction in a common target layout.
pub const Family = struct {
    rows: Matrix(i64),
    target: []const i64,

    pub fn bounds(f: Family) !Bounds {
        if (f.rows.cols != f.target.len) return error.InvalidShape;
        var r: u32 = 0;
        var q: u32 = 0;
        for (f.target) |x| r = @max(r, logCeil(@abs(x)));
        for (f.rows.data) |x| q = @max(q, logCeil(@abs(x)));
        return .{ .dimension_bits = logCeil(f.target.len), .target_bits = r, .term_bits = q };
    }
    pub const Report = struct {
        coefficient_height: u64,
        guaranteed_bits: ?u64,
        exact: bool,
        high_entries: usize,
        low_entries: usize,
        both_entries: usize,
    };

    /// Check every output against the modular lattice and the absolute
    /// tolerance. The returned implication uses Comparison.test_of_near.
    pub fn check(f: Family, a: Allocator, scalars: []const wide.Atom, k: i64) !Report {
        if (k < 0) return error.InvalidPrecision;
        if (scalars.len != f.rows.rows) return error.InvalidShape;
        const b = try f.bounds();
        var result = Report{
            .coefficient_height = 0,
            .guaranteed_bits = b.guaranteed(@intCast(k)),
            .exact = true,
            .high_entries = 0,
            .low_entries = 0,
            .both_entries = 0,
        };
        for (scalars) |x| {
            var s = try wide.Sum.fromAtom(a, x);
            defer s.deinit(a);
            result.coefficient_height = @max(result.coefficient_height, s.height());
        }
        for (f.target, 0..) |x, j| {
            var diff = try wide.Sum.fromAtom(a, .{ .m = x, .exp = 0 });
            defer diff.deinit(a);
            for (scalars, 0..) |c, i| {
                const val = f.rows.get(i, j);
                if (val == 0 or c.m == 0) continue;
                if (math.mul(i128, val, c.m)) |m| {
                    try diff.add(a, .{ .m = m, .exp = c.exp }, true);
                } else |_| {
                    var u = try wide.Sum.fromAtom(a, c);
                    defer u.deinit(a);
                    var v = try wide.Sum.fromAtom(a, .{ .m = val, .exp = 0 });
                    defer v.deinit(a);
                    var t = try u.mul(a, v);
                    defer t.deinit(a);
                    try diff.append(a, t, true);
                }
            }
            if (diff.signum() == 0) continue;
            result.exact = false;
            var low = try diff.residue(a, k);
            defer low.deinit(a);
            if (!try low.small(a, k)) return error.Inaccurate;
            const l = low.signum() != 0;
            const h = !try diff.eql(a, low);
            result.low_entries += @intFromBool(l);
            result.high_entries += @intFromBool(h);
            result.both_entries += @intFromBool(l and h);
        }
        return result;
    }
    /// A negative witness for the exact short-test clause. This check
    /// concerns just the given rows, never all possible restrictions.
    pub fn obstruction(f: Family, vector: []const i64, h: u32) !bool {
        if (vector.len != f.target.len or f.rows.cols != f.target.len) return error.InvalidShape;
        for (vector) |x| if (logCeil(@abs(x)) > h) return false;
        if (dot(vector, f.target) == 0) return false;
        for (0..f.rows.rows) |i| if (dot(vector, f.rows.row(i)) != 0) return false;
        return true;
    }
    // An i64 product takes ≤127 signed bits. At most 2^64 terms fit in a slice.
    fn dot(x: []const i64, y: []const i64) i256 {
        var value: i256 = 0;
        for (x, y) |u, v| value += @as(i256, u) * v;
        return value;
    }
};

/// An owned expansion of the supplied local maps into signed planes.
/// The coefficients stay separate, even when exponents are far apart.
pub const Expansion = struct {
    rows: Matrix(i64),
    scalars: []const wide.Atom,
    copies: []const usize,
    shape: []const usize,

    pub fn deinit(e: *Expansion) void {
        const a = e.rows.allocator;
        a.free(e.shape);
        a.free(e.copies);
        a.free(e.scalars);
        e.rows.deinit();
        e.* = undefined;
    }

    const Collector = struct {
        allocator: Allocator,
        supply: Tensor(i64),
        values: std.ArrayList(i64) = .empty,
        factors: std.ArrayList(wide.Atom) = .empty,
        copies: std.ArrayList(usize) = .empty,
        pub fn visit(self: *Collector, copy: usize, exponent: i128, local: []const Matrix(i64)) !void {
            const a = self.allocator;
            var y = try self.supply.restrict(a, local);
            defer y.deinit();
            try self.values.appendSlice(a, y.data);
            try self.factors.append(a, .{ .m = 1, .exp = math.cast(i64, exponent) orelse return error.Overflow });
            try self.copies.append(a, copy);
        }
    };

    pub fn init(a: Allocator, supply: Tensor(i64), maps: Maps(D), max_terms: usize) !Expansion {
        if (maps.terms.len == 0 or supply.dims.len != maps.terms[0].len) return error.InvalidShape;
        const shape = try a.alloc(usize, supply.dims.len);
        errdefer a.free(shape);
        for (maps.terms[0], supply.dims, shape) |m, dim, *out| {
            if (m.cols != dim) return error.InvalidShape;
            out.* = m.rows;
        }
        const size = try layout.size(shape);
        var collector = Collector{ .allocator = a, .supply = supply };
        defer collector.values.deinit(a);
        defer collector.factors.deinit(a);
        defer collector.copies.deinit(a);
        const count = try template.all(a, maps, max_terms, &collector);
        const values = try collector.values.toOwnedSlice(a);
        errdefer a.free(values);
        const scalars = try collector.factors.toOwnedSlice(a);
        errdefer a.free(scalars);
        return .{
            .rows = .{ .allocator = a, .rows = count, .cols = size, .data = values },
            .scalars = scalars,
            .copies = try collector.copies.toOwnedSlice(a),
            .shape = shape,
        };
    }
    pub fn family(e: Expansion, target: Tensor(i64)) !Family {
        if (!std.mem.eql(usize, target.dims, e.shape)) return error.InvalidShape;
        return .{ .rows = e.rows, .target = target.data };
    }
};

fn runExample(a: Allocator) !void {
    const t = std.testing;
    var u = try Tensor(i64).fromSlice(a, &.{ 1, 2 }, &.{ 1, 1 });
    defer u.deinit();
    var v = try Tensor(i64).fromSlice(a, &.{ 1, 2 }, &.{ 1, 257 });
    defer v.deinit();
    var left = try Matrix(D).fromSlice(a, 1, 1, &.{try D.init(131073, -17)});
    defer left.deinit();
    var right = try Matrix(D).identity(a, 2);
    defer right.deinit();
    var maps = try Maps(D).init(a, &.{&.{ left, right }});
    defer maps.deinit();
    var e = try Expansion.init(a, v, maps, 2);
    defer e.deinit();
    const f = try e.family(u);
    const report = try f.check(a, e.scalars, 8);
    try t.expectEqual(2, report.guaranteed_bits.?);
    try t.expectEqual(1, report.both_entries);
    try t.expectEqual(2, report.low_entries);
    try t.expectEqual(17, report.coefficient_height);
    try t.expect(!try f.obstruction(&.{ 257, -1 }, 8));
    try t.expect(try f.obstruction(&.{ 257, -1 }, 9));
    for (0..9) |i| for (0..9) |j| {
        try t.expect(!try f.obstruction(&.{ @as(i64, @intCast(i)) - 4, @as(i64, @intCast(j)) - 4 }, 2));
    };
    const b = try f.bounds();
    try t.expectEqual(7, try b.required(2));
    try t.expectEqual(29, (try b.transfer(8)).test_bits);
}

test "two-error combination implies bounded short tests on the actual digit planes" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, runExample, .{});
}
test "shared high and low error, large coefficients and cancellation" {
    const a = std.testing.allocator;
    const t = std.testing;
    const x = math.maxInt(i64);
    const m = math.maxInt(i128);
    var rows = try Matrix(i64).fromSlice(a, 4, 1, &.{ x, -x, 1, 1 });
    defer rows.deinit();
    const f = Family{ .rows = rows, .target = &.{0} };
    const c = [_]wide.Atom{ .{ .m = m, .exp = 0 }, .{ .m = m, .exp = 0 }, .{ .m = 1, .exp = 1000 }, .{ .m = 1, .exp = -1000 } };
    const report = try f.check(a, &c, 1000);
    try t.expectEqual(1, report.both_entries);
    try t.expectError(error.Inaccurate, f.check(a, &c, 1001));
    try t.expectError(error.InvalidShape, f.check(a, c[0..1], 1));
    try t.expectError(error.InvalidPrecision, f.check(a, &c, -1));
    try t.expect((try f.bounds()).guaranteed(0) == null);
}
