//! Integral dictionaries for arbitrary rational local maps. A color is
//! an actual nonzero local coefficient. Filtering on colors turns each
//! map into a 0/1 matrix. A joint choice of colors gives one integral row.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const Matrix = @import("matrix.zig").Matrix;
const Tensor = @import("tensor.zig").Tensor;
const Q = @import("algebra.zig").Rational;
const Maps = @import("restriction.zig").Maps(Q);
const layout = @import("layout.zig");

pub const Limits = struct {
    max_terms: usize = 100_000,
    max_cells: usize = 1_000_000,
    max_power: usize = 64,
};

pub const Dictionary = struct {
    rows: Matrix(i64),
    factors: []const Q,

    pub fn deinit(self: *Dictionary) void {
        self.rows.allocator.free(self.factors);
        self.rows.deinit();
        self.* = undefined;
    }

    pub fn at(self: Dictionary, j: usize) !Q {
        if (j >= self.rows.cols) return error.InvalidIndex;
        if (self.factors.len != self.rows.rows or self.rows.data.len != try math.mul(usize, self.rows.rows, self.rows.cols)) return error.InvalidShape;
        var sum = Q.zero;
        for (self.factors, 0..) |c, i| sum = try sum.add(try c.mul(Q.int(self.rows.get(i, j))));
        return sum;
    }

    pub fn verify(self: Dictionary, values: []const Q) !void {
        if (values.len != self.rows.cols) return error.InvalidShape;
        for (values, 0..) |expected, j| if (!(try self.at(j)).eql(expected)) return error.WrongValue;
    }

    pub fn init(a: A, supply: Tensor(i64), maps: Maps, limits: Limits) !Dictionary {
        try checkSize(supply, maps, 1, limits);
        return collect(a, supply, maps, limits);
    }
};

fn checkSize(supply: Tensor(i64), maps: Maps, n: usize, limits: Limits) !void {
    if (maps.terms.len == 0 or supply.dims.len == 0 or supply.data.len != try layout.size(supply.dims)) return error.InvalidShape;
    if (n == 0 or n > limits.max_power) return error.PowerLimit;
    const copies = try math.powi(usize, maps.terms.len, n);
    if (copies > limits.max_terms) return error.TermLimit;
    var peak: usize = 1;
    var entries: usize = 0;
    for (maps.terms) |term| {
        if (term.len != supply.dims.len) return error.InvalidShape;
        for (term, maps.terms[0], supply.dims) |m, first, dim| {
            if (m.cols != dim or m.rows == 0 or m.rows != first.rows or m.data.len != try math.mul(usize, dim, m.rows)) return error.InvalidShape;
            for (m.data) |c| if (c.den <= 0) return error.InvalidDenominator;
        }
    }
    for (maps.terms[0]) |m| {
        peak = try math.mul(usize, peak, @max(m.rows, m.cols));
        entries = try math.add(usize, entries, try math.powi(usize, m.data.len, n));
    }
    if (try math.powi(usize, peak, n) > limits.max_cells or try math.mul(usize, entries, copies) > limits.max_cells) return error.CellLimit;
}

fn collect(a: A, supply: Tensor(i64), maps: Maps, limits: Limits) !Dictionary {
    const sites = supply.dims.len;
    const local = try a.alloc(Matrix(i64), sites);
    defer a.free(local);
    var count: usize = 0;
    defer for (local[0..count]) |*m| m.deinit();
    var cols: usize = 1;
    for (maps.terms[0], 0..) |m, i| {
        cols = try math.mul(usize, cols, m.rows);
        local[i] = try Matrix(i64).init(a, m.rows, m.cols);
        count += 1;
    }
    const choices = try a.alloc(std.ArrayList(Q), sites);
    defer a.free(choices);
    @memset(choices, .empty);
    defer for (choices) |*c| c.deinit(a);
    var data: std.ArrayList(i64) = .empty;
    defer data.deinit(a);
    var factors: std.ArrayList(Q) = .empty;
    defer factors.deinit(a);
    var visited: usize = 0;
    for (maps.terms) |term| {
        var total: usize = 1;
        for (term, choices) |m, *c| {
            c.clearRetainingCapacity();
            next: for (m.data) |x| {
                if (x.num == 0) continue;
                for (c.items) |other| if (x.eql(other)) continue :next;
                try c.append(a, x);
            }
            total = try math.mul(usize, total, c.items.len);
        }
        visited = try math.add(usize, visited, total);
        if (visited > limits.max_terms) return error.TermLimit;
        if (try math.mul(usize, visited, cols) > limits.max_cells) return error.CellLimit;
        for (0..total) |idx| {
            var ix = idx;
            var factor = Q.one;
            for (term, choices, local) |m, c, mask| {
                const color = c.items[ix % c.items.len];
                ix /= c.items.len;
                factor = try factor.mul(color);
                for (m.data, mask.data) |x, *bit| bit.* = @intFromBool(x.eql(color));
            }
            var row = try supply.restrict(a, local);
            defer row.deinit();
            if (row.supportSize() == 0) continue;
            try data.appendSlice(a, row.data);
            try factors.append(a, factor);
        }
    }
    const terms = try factors.toOwnedSlice(a);
    errdefer a.free(terms);
    return .{ .rows = .{ .allocator = a, .cols = cols, .rows = terms.len, .data = try data.toOwnedSlice(a) }, .factors = terms };
}

/// Powers are returned in word order (copy 0, copy 1, ...), matching
/// the finite tuples used by the Lean definitions.
pub const Powers = struct {
    allocator: A,
    groups: []Dictionary,
    dimension: usize,

    pub fn deinit(self: *Powers) void {
        for (self.groups) |*g| g.deinit();
        self.allocator.free(self.groups);
        self.* = undefined;
    }

    pub fn init(a: A, supply: Tensor(i64), maps: Maps, b: usize, limits: Limits) !Powers {
        try checkSize(supply, maps, b, limits);
        const groups = try a.alloc(Dictionary, b);
        errdefer a.free(groups);
        var done: usize = 0;
        errdefer for (groups[0..done]) |*g| g.deinit();
        const dims = try a.alloc(usize, supply.dims.len);
        defer a.free(dims);
        for (dims, maps.terms[0]) |*d, m| d.* = m.rows;
        const dim = try layout.size(dims);
        var remaining = limits;
        for (groups, 1..) |*g, s| {
            var v = try supply.power(a, s);
            defer v.deinit();
            var t = try maps.power(a, s);
            defer t.deinit();
            g.* = try collect(a, v, t, remaining);
            done += 1;
            remaining.max_cells -= g.rows.data.len;
            remaining.max_terms -= g.rows.rows;
            if (s > 1 and dim > 1 and g.rows.rows > 0) {
                const buf = try a.alloc(i64, g.rows.cols);
                defer a.free(buf);
                const perm = try a.alloc(usize, g.rows.cols);
                defer a.free(perm);
                for (perm, 0..) |*p, i| p.* = try groupedIndex(dims, dim, s, i);
                for (0..g.rows.rows) |i| {
                    const row = g.rows.row(i);
                    for (buf, perm) |*x, index| x.* = row[index];
                    @memcpy(row, buf);
                }
            }
        }
        return .{ .allocator = a, .groups = groups, .dimension = dim };
    }

    /// Check the span equation at each power against the claimed
    /// single-block approximant, independently of the generating maps.
    pub fn verify(self: Powers, values: []const Q) !void {
        if (values.len != self.dimension or values.len == 0) return error.InvalidShape;
        var cols: usize = 1;
        for (self.groups, 1..) |dict, s| {
            cols = try math.mul(usize, cols, self.dimension);
            if (dict.rows.cols != cols) return error.InvalidShape;
            for (0..cols) |j| {
                var v = Q.one;
                var i = j;
                for (0..s) |_| {
                    v = try v.mul(values[i % values.len]);
                    i /= values.len;
                }
                if (!v.eql(try dict.at(j))) return error.WrongValue;
            }
        }
    }
};

/// Move the site index in front of the copy index.
fn groupedIndex(dims: []const usize, dim: usize, s: usize, word: usize) !usize {
    var out: usize = 0;
    var stride = dim;
    for (dims) |d| {
        stride /= d;
        var x = word;
        var group: usize = 0;
        var factor: usize = 1;
        for (0..s) |_| {
            group += ((x % dim) / stride % d) * factor;
            factor = try math.mul(usize, factor, d);
            x /= dim;
        }
        out = try math.add(usize, try math.mul(usize, out, factor), group);
    }
    return out;
}

fn paletteCase(a: A) !void {
    var v = try Tensor(i64).fromSlice(a, &.{ 2, 1 }, &.{ 2, -1 });
    defer v.deinit();
    const c = try Q.init(2, 3);
    const h = try Q.init(-1, 5);
    var f = try Matrix(Q).fromSlice(a, 2, 2, &.{ c, Q.zero, c, h });
    defer f.deinit();
    var g = try Matrix(Q).fromSlice(a, 2, 1, &.{ Q.int(2), Q.int(-1) });
    defer g.deinit();
    var t = try Maps.init(a, &.{&.{ f, g }});
    defer t.deinit();
    var y = try Tensor(Q).fromSlice(a, v.dims, &.{ Q.int(2), Q.int(-1) });
    defer y.deinit();
    var u = try t.apply(a, y);
    defer u.deinit();
    var p = try Powers.init(a, v, t, 2, .{});
    defer p.deinit();
    try p.verify(u.data);
    try std.testing.expectEqual(4, p.groups[0].rows.rows);
    try std.testing.expectEqual(9, p.groups[1].rows.rows);
    p.groups[1].rows.data[0] += 1;
    try std.testing.expectError(error.WrongValue, p.verify(u.data));
    try std.testing.expectError(error.TermLimit, Dictionary.init(std.testing.allocator, v, t, .{ .max_terms = 3 }));
}
test "rational indicator dictionaries identify repeated products across two copies" {
    try paletteCase(std.testing.allocator);
}
test "palette cleanup on allocation failure" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, paletteCase, .{});
}
