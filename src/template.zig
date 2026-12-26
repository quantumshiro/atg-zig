//! §5.10. Compile supplied local dyadic maps into signed restrictions.
//! Only retained digit words are evaluated. Recompute G and L at the
//! output, so the correction sizes do not depend on the input map heights.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const modular = @import("modular.zig");
const D = @import("algebra.zig").Dyadic;
const Maps = @import("restriction.zig").Maps;
const Matrix = @import("matrix.zig").Matrix;
const Tensor = @import("tensor.zig").Tensor;
const layout = @import("layout.zig");

pub const search = @import("template_search.zig");
pub const batch = @import("template_batch.zig");

/// The explicit sufficient constant proved by Templates.wire. p and q
/// bound the base-2 logs of the target and largest alternative entry counts.
pub fn margin(p: u32, q: u32) !u32 {
    return math.cast(u32, 3 * @as(u64, p) + q + 6) orelse error.Overflow;
}

pub const Budget = struct {
    width: u32,
    low: u32,
    high: u32,
    extra: u32,
    /// floor(δm).
    selector_bits: u32,

    pub const Range = struct { bottom: i32, low: i32, high: i32, top: i32, error_bits: u32 };
    pub fn range(b: Budget) !Range {
        if (b.width == 0 or b.low == 0 or b.high == 0 or b.selector_bits > b.width) return error.InvalidParameter;
        const l = @as(u64, b.low) * b.width;
        const h = @as(u64, b.high) * b.width;
        const headroom = @as(u64, b.extra) * b.width;
        if (headroom > math.maxInt(i32) or @max(h, l) > math.maxInt(i32) - headroom) return error.Overflow;
        return .{ .bottom = -@as(i32, @intCast(l + headroom)), .low = @intCast(l), .high = @intCast(h), .top = @intCast(h + headroom), .error_bits = @intCast(headroom) };
    }
};

pub const Correction = struct {
    /// Flat input coordinate of a product of standard basis vectors.
    index: usize,
    sign: i8,
    exponent: i32,
};

pub const Result = struct {
    entries: Tensor(modular.Triple),
    kept: usize,
    high: []Correction,
    low: []Correction,

    pub fn deinit(self: *Result) void {
        const a = self.entries.allocator;
        a.free(self.high);
        a.free(self.low);
        self.entries.deinit();
        self.* = undefined;
    }
};

fn within(count: usize, bits: u32) bool {
    return bits >= @bitSizeOf(usize) or count <= @as(usize, 1) << @intCast(bits);
}
fn appendDigits(a: Allocator, out: *std.ArrayList(Correction), v: D, i: usize, bottom: i32, top: i32, cap: u32) !void {
    var abs = @abs(v.m);
    while (abs != 0) : (abs &= abs - 1) {
        const e = try math.add(i32, v.exp, @ctz(abs));
        if (e < bottom or e > top) return error.CorrectionExponent;
        if (!within(out.items.len + 1, cap)) return error.CorrectionBudget;
        try out.append(a, .{ .index = i, .sign = if (v.m > 0) 1 else -1, .exponent = e });
    }
}

/// A visitor can retain the descriptors instead of allocating dense outputs.
/// visit(copy_index, exponent, local_maps) borrows the maps for one call.
/// The copy index identifies the product of alternatives being restricted.
pub fn enumerate(a: Allocator, maps: Maps(D), budget: Budget, visitor: anytype) !usize {
    return walk(a, maps, true, try budget.range(), budget.selector_bits, math.maxInt(usize), visitor);
}

/// All nonzero digit combinations, including those outside a precision
/// window. The exponent of each product is signed and accumulated in i128.
pub fn all(a: Allocator, maps: Maps(D), max_terms: usize, visitor: anytype) !usize {
    return walk(a, maps, false, null, @bitSizeOf(usize), max_terms, visitor);
}

fn walk(a: Allocator, maps: Maps(D), comptime truncate: bool, window: ?Budget.Range, bits: u32, max_terms: usize, visitor: anytype) !usize {
    if (maps.terms.len == 0) return error.EmptySet;
    const n = maps.terms[0].len;
    const planes = try a.alloc(modular.Planes, n);
    defer a.free(planes);
    const local = try a.alloc(Matrix(i64), n);
    defer a.free(local);
    const sizes = try a.alloc(usize, n);
    defer a.free(sizes);
    const digits = try a.alloc(usize, n);
    defer a.free(digits);
    var count: usize = 0;
    outer: for (maps.terms, 0..) |term, copy| {
        var done: usize = 0;
        defer for (0..done) |k| {
            planes[k].deinit();
            local[k].deinit();
        };
        for (term, 0..) |m, k| {
            planes[k] = try modular.Planes.init(a, m.data);
            errdefer planes[k].deinit();
            local[k] = try Matrix(i64).init(a, m.rows, m.cols);
            done += 1;
            sizes[k] = planes[k].exponents.len;
            if (sizes[k] == 0) continue :outer;
        }
        const product = try layout.size(sizes);
        if (!truncate and product > max_terms - count) return error.CopyBudgetExceeded;
        for (0..product) |i| {
            try layout.decode(sizes, i, digits);
            var sum: i128 = 0;
            for (planes, digits) |p, d| sum += p.exponents[d];
            if (window) |bounds| {
                if (sum < bounds.bottom or sum >= bounds.high) continue;
            }
            count = try math.add(usize, count, 1);
            if (!within(count, bits)) return error.CopyBudgetExceeded;
            for (local, planes, digits) |m, p, d| {
                for (m.data, p.plane(d)) |*x, y| x.* = y;
            }
            try visitor.visit(copy, if (truncate) @as(i32, @intCast(sum)) else sum, local);
        }
    }
    return count;
}

const Accumulator = struct {
    entries: Tensor(modular.Triple),
    supplies: []const Tensor(i64),
    pub fn visit(self: Accumulator, copy: usize, e: i32, local: []const Matrix(i64)) !void {
        const x = self.supplies[if (self.supplies.len == 1) 0 else copy];
        var term = try x.restrict(self.entries.allocator, local);
        defer term.deinit();
        if (!std.mem.eql(usize, self.entries.dims, term.dims)) return error.InvalidShape;
        for (self.entries.data, term.data) |*entry, v| entry.z = try entry.z.add(try D.init(v, e));
    }
};

/// Supply one common tensor or one per alternative. Each map's rows
/// are the dimensions of the already powered demand X^m.
pub fn compile(a: Allocator, demand: Tensor(i64), supplies: []const Tensor(i64), maps: Maps(D), budget: Budget) !Result {
    if (maps.terms.len == 0 or (supplies.len != 1 and supplies.len != maps.terms.len)) return error.InvalidShape;
    const bounds = try budget.range();
    for (maps.terms, 0..) |term, i| {
        const s = supplies[if (supplies.len == 1) 0 else i];
        if (s.dims.len != demand.dims.len or term.len != demand.dims.len) return error.InvalidShape;
        for (term, s.dims, demand.dims) |m, c, r| {
            if (m.cols != c or m.rows != r) return error.InvalidShape;
        }
    }
    var entries = try Tensor(modular.Triple).init(a, demand.dims);
    errdefer entries.deinit();
    const kept = try enumerate(a, maps, budget, Accumulator{ .entries = entries, .supplies = supplies });
    var high: std.ArrayList(Correction) = .empty;
    defer high.deinit(a);
    var low: std.ArrayList(Correction) = .empty;
    defer low.deinit(a);
    for (entries.data, demand.data, 0..) |*entry, x, i| {
        if (x != 0 and x != 1) return error.InvalidDemand;
        const split = try modular.split(try (try D.init(x, 0)).sub(entry.z), bounds.high);
        if (!modular.small(split.low, bounds.low)) return error.Inaccurate;
        entry.high = split.high;
        entry.low = split.low;
        try appendDigits(a, &high, entry.high, i, bounds.high, bounds.top, bounds.error_bits);
        try appendDigits(a, &low, entry.low, i, bounds.bottom, -bounds.low, bounds.error_bits);
    }
    const hi = try high.toOwnedSlice(a);
    errdefer a.free(hi);
    return .{ .entries = entries, .kept = kept, .high = hi, .low = try low.toOwnedSlice(a) };
}

fn example(a: Allocator) !void {
    const t = std.testing;
    var x = try Tensor(i64).fromSlice(a, &.{ 2, 2 }, &.{ 1, 0, 0, 1 });
    defer x.deinit();
    const three = try D.init(3, 0);
    var m = try Matrix(D).fromSlice(a, 2, 2, &.{ three, .pow2(15), .pow2(-20), try D.init(33, -5) });
    defer m.deinit();
    var n = try Matrix(D).fromSlice(a, 2, 2, &.{ three, D.zero, D.zero, D.one });
    defer n.deinit();
    var maps = try Maps(D).init(a, &.{&.{ m, n }});
    defer maps.deinit();
    const budget = Budget{ .width = 3, .low = 1, .high = 1, .extra = 2, .selector_bits = 3 };
    var result = try compile(a, x, &.{x}, maps, budget);
    defer result.deinit();
    try t.expectEqual(6, result.kept);
    for (result.entries.data, x.data) |entry, v| try t.expect((try entry.total()).eql(try D.init(v, 0)));
    try t.expectEqualSlices(Correction, &.{.{ .index = 0, .sign = -1, .exponent = 3 }}, result.high);
    try t.expectEqualSlices(Correction, &.{.{ .index = 3, .sign = -1, .exponent = -5 }}, result.low);
}
test "wire template emits separate bounded output corrections and cleans up every allocation" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, example, .{});
}

test {
    std.testing.refAllDecls(search);
    std.testing.refAllDecls(batch);
}
