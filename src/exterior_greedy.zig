//! B.3 and B.6. Threshold certificates and labelled subsets of a column list.
const std = @import("std");
const alg = @import("algebra.zig");
const exterior = @import("exterior.zig");
const layout = @import("layout.zig");
const Matrix = @import("matrix.zig").Matrix;
const Allocator = std.mem.Allocator;
const finite = alg.Ops(f64).check;

/// The weak upper level set contains all tied columns. It has this rank
/// and a maximum-weight basis must meet it in exactly that many columns.
pub const Level = struct {
    weight: f64,
    columns: usize,
    rank: usize,
};

fn descending(w: []const f64, i: usize, j: usize) bool {
    return w[i] > w[j] or (w[i] == w[j] and i < j);
}

/// A finite certificate for a proposed maximizing tuple. Any choice
/// within a tie is accepted when the level counts and independence hold.
pub const Certificate = struct {
    allocator: Allocator,
    selected: []usize,
    levels: []Level,
    value: f64,

    pub fn deinit(self: *Certificate) void {
        self.allocator.free(self.selected);
        self.allocator.free(self.levels);
        self.* = undefined;
    }

    pub fn build(comptime K: type, a: Allocator, v: Matrix(K), w: []const f64) !Certificate {
        const selected = try a.alloc(usize, v.rows);
        defer a.free(selected);
        _ = try exterior.maxBasis(K, a, v, w, selected);
        return certify(K, a, v, w, selected);
    }

    pub fn certify(comptime K: type, a: Allocator, v: Matrix(K), w: []const f64, selected: []const usize) !Certificate {
        if (w.len != v.cols or selected.len != v.rows) return error.InvalidShape;
        if (try exterior.rankOf(K, a, v, selected) != v.rows) return error.DependentBasis;
        const order = try a.alloc(usize, v.cols);
        defer a.free(order);
        for (w, order, 0..) |x, *i, j| {
            _ = try finite(x);
            i.* = j;
        }
        std.mem.sort(usize, order, w, descending);
        var levels: std.ArrayList(Level) = .empty;
        errdefer levels.deinit(a);
        var hits: usize = 0;
        for (order, 1..) |i, k| {
            hits += @intFromBool(layout.contains(selected, i));
            if (k < order.len and w[order[k]] == w[i]) continue;
            const r = try exterior.rankOf(K, a, v, order[0..k]);
            if (hits != r) return error.NotMaximum;
            try levels.append(a, .{ .weight = w[i], .columns = k, .rank = r });
        }
        var value: f64 = 0;
        for (selected) |i| value = try finite(value + w[i]);
        const cols = try a.dupe(usize, selected);
        errdefer a.free(cols);
        return .{ .allocator = a, .selected = cols, .levels = try levels.toOwnedSlice(a), .value = value };
    }

    /// Recompute ranks and counts from the matrix and weights. The stored
    /// certificate is untrusted and the original matrix is borrowed.
    pub fn verify(self: Certificate, comptime K: type, a: Allocator, v: Matrix(K), w: []const f64) !void {
        var other = try certify(K, a, v, w, self.selected);
        defer other.deinit();
        if (self.value != other.value or self.levels.len != other.levels.len) return error.InvalidCertificate;
        for (self.levels, other.levels) |x, y| {
            if (x.weight != y.weight or x.columns != y.columns or x.rank != y.rank) return error.InvalidCertificate;
        }
    }
};

/// Whether column i is in the span of the given labelled columns.
/// For the span rule, the labels in 'at_site' and i must carry identical
/// positions and scores. This routine checks only the linear hypothesis.
pub fn inSpan(comptime K: type, a: Allocator, v: Matrix(K), at_site: []const usize, i: usize) !bool {
    if (i >= v.cols) return error.InvalidIndex;
    const rank = try exterior.rankOf(K, a, v, at_site);
    if (layout.contains(at_site, i)) return true;
    const added = try a.alloc(usize, at_site.len + 1);
    defer a.free(added);
    @memcpy(added[0..at_site.len], at_site);
    added[at_site.len] = i;
    return try exterior.rankOf(K, a, v, added) == rank;
}

/// The rank-two example from B.1 with columns e₁, e₂, e₁, e₁+e₂.
pub fn shearMaximum(w: [4]f64) !f64 {
    for (w) |x| _ = try finite(x);
    const a = @max(w[0], w[2]);
    return finite(@max(a + @max(w[1], w[3]), w[1] + w[3]));
}

/// Maximum over the bases contained in the labelled subset. A missing
/// basis means the subset fails to span, regardless of its weights.
pub fn maximumOn(b: exterior.Bases, w: []const f64, allowed: []const usize) !f64 {
    if (w.len != b.columns) return error.InvalidShape;
    try layout.checkSet(b.columns, allowed);
    for (w) |x| _ = try finite(x);
    var best: ?f64 = null;
    next: for (0..b.count()) |i| {
        for (b.basis(i)) |j| if (!layout.contains(allowed, j)) continue :next;
        var value: f64 = 0;
        for (b.basis(i)) |j| value = try finite(value + w[j]);
        best = @max(value, best orelse value);
    }
    return best orelse error.NotSpanning;
}

pub const Submodular = struct {
    left: f64,
    right: f64,
    both: f64,
    either: f64,

    pub fn slack(self: Submodular) !f64 {
        return finite((self.left - self.both) - (self.either - self.right));
    }
};

/// B.3 at one common direction. Columns with equal vectors still have
/// distinct labels. Integrate the four values against the same law.
pub fn submodular(a: Allocator, b: exterior.Bases, w: []const f64, x: []const usize, y: []const usize) !Submodular {
    try layout.checkSet(b.columns, x);
    try layout.checkSet(b.columns, y);
    const both = try a.alloc(usize, @min(x.len, y.len));
    defer a.free(both);
    const either = try a.alloc(usize, b.columns);
    defer a.free(either);
    var i: usize = 0;
    var j: usize = 0;
    for (0..b.columns) |k| {
        const left = layout.contains(x, k);
        const right = layout.contains(y, k);
        if (left and right) {
            both[i] = k;
            i += 1;
        }
        if (left or right) {
            either[j] = k;
            j += 1;
        }
    }
    return .{
        .both = try maximumOn(b, w, both[0..i]),
        .either = try maximumOn(b, w, either[0..j]),
        .left = try maximumOn(b, w, x),
        .right = try maximumOn(b, w, y),
    };
}

test "B.6 threshold certificate includes ties and validates negative scores" {
    const t = std.testing;
    const a = t.allocator;
    var v = try Matrix(i64).fromSlice(a, 2, 4, &.{ 1, 0, 1, 1, 0, 1, 0, 1 });
    defer v.deinit();
    const w = [_]f64{ 5, -2, 5, -3 };
    var proof = try Certificate.build(i64, a, v, &w);
    defer proof.deinit();
    try proof.verify(i64, a, v, &w);
    try t.expectEqual(3, proof.levels.len);
    try t.expectEqual(2, proof.levels[0].columns);
    try t.expectEqual(1, proof.levels[0].rank);
    try t.expectEqual(try shearMaximum(w), proof.value);
    var tied = try Certificate.certify(i64, a, v, &w, &.{ 1, 2 });
    defer tied.deinit();
    try tied.verify(i64, a, v, &w);
    proof.levels[0].rank += 1;
    try t.expectError(error.InvalidCertificate, proof.verify(i64, a, v, &w));
    try t.expectError(error.NotMaximum, Certificate.certify(i64, a, v, &w, &.{ 2, 3 }));
    try t.expectError(error.DependentBasis, Certificate.certify(i64, a, v, &w, &.{ 0, 2 }));
    try t.expectError(error.DuplicateIndex, Certificate.certify(i64, a, v, &w, &.{ 0, 0 }));
    try t.expectError(error.NonFinite, Certificate.certify(i64, a, v, &.{ 1, 0, 0, std.math.nan(f64) }, &.{ 0, 1 }));
}

test "B.3 labelled spans and submodularity on a common direction" {
    const t = std.testing;
    const a = t.allocator;
    const K = alg.PrimeField(2);
    var v = try Matrix(K).fromSlice(a, 2, 4, &.{ K.one, K.zero, K.one, K.one, K.zero, K.one, K.zero, K.one });
    defer v.deinit();
    var b = try exterior.Bases.init(K, a, v);
    defer b.deinit();
    try t.expect(try inSpan(K, a, v, &.{0}, 2));
    try t.expect(!try inSpan(K, a, v, &.{0}, 1));
    try t.expect(try inSpan(K, a, v, &.{ 0, 1 }, 3));
    const w = [_]f64{ 0, 1, 3, 4 };
    const s = try submodular(a, b, &w, &.{ 0, 1, 2 }, &.{ 0, 1, 3 });
    try t.expectEqual(1, s.both);
    try t.expectEqual(7, s.either);
    try t.expect(try s.slack() >= 0);
    try t.expectError(error.NotSpanning, submodular(a, b, &w, &.{ 0, 1 }, &.{ 0, 3 }));
    try t.expectError(error.InvalidIndex, inSpan(K, a, v, &.{0}, 4));
}
