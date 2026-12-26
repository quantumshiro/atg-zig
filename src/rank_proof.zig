//! Theorem 2.1 with an explicit witness: index the disjoint identity blocks,
//! find one with small error, then exhibit an invertible perturbed minor.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const shared = @import("shared.zig");
const alg = @import("algebra.zig");
const Q = alg.Rational;
const Tensor = @import("tensor.zig").Tensor;
const Matrix = @import("matrix.zig").Matrix;
const layout = @import("layout.zig");
const nf = @import("number_field.zig");

pub const Blocks = struct {
    allocator: Allocator,
    r: usize,
    /// Successive groups of r point into the original flattening.
    rows: []usize,
    cols: []usize,
    pub fn deinit(b: *Blocks) void {
        b.allocator.free(b.rows);
        b.allocator.free(b.cols);
        b.* = undefined;
    }
    pub fn init(a: Allocator, t: shared.Target, left: []const usize) !Blocks {
        const r = try t.cutRank(left);
        const inside = try layout.mask(a, t.sites, left);
        defer a.free(inside);
        const dims = try t.dimensions(a);
        defer a.free(dims);
        _ = try layout.size(dims);
        var nr = r;
        var nc = r;
        for (t.labels) |l| {
            if (l.crosses(left)) continue;
            if (inside[l.sites[0]]) nr *= l.dim else nc *= l.dim;
        }
        const rows = try a.alloc(usize, nr);
        errdefer a.free(rows);
        const cols = try a.alloc(usize, nc);
        errdefer a.free(cols);
        const coords = try a.alloc(usize, t.sites);
        defer a.free(coords);
        for ([_]bool{ true, false }) |is_row| {
            const ids = if (is_row) rows else cols;
            for (ids, 0..) |*out, i| {
                @memset(coords, 0);
                var outer = i / r;
                var crossing = i % r;
                var j = t.labels.len;
                // Sorted by the internal word first, then crossing word.
                @memset(dims, 1);
                while (j > 0) {
                    j -= 1;
                    const l = t.labels[j];
                    const which = if (l.crosses(left)) &crossing else if (inside[l.sites[0]] == is_row) &outer else continue;
                    const v = which.* % l.dim;
                    which.* /= l.dim;
                    for (l.sites) |s| if (inside[s] == is_row) {
                        coords[s] += v * dims[s];
                        dims[s] *= l.dim;
                    };
                }
                out.* = 0;
                for (inside, dims, coords) |side, d, v| if (side == is_row) {
                    out.* = out.* * d + v;
                };
            }
        }
        return .{ .allocator = a, .r = r, .rows = rows, .cols = cols };
    }
};

pub const Result = struct {
    target_rank: usize,
    rank: usize,
    perturbed_rank: usize,
    block_row: usize,
    block_col: usize,
    epsilon_squared: Q,
    block_error_squared: Q,
    determinant: Q,
    valuation: i32,
    /// Ceiling of (sq - ord₂(det))/(q+b) from the actual minor.
    minor_lower: usize,
    /// The real-valued bound stated in 2.1, using the full error.
    uniform_lower: f64,
};

pub fn inspect(a: Allocator, t: shared.Target, left: []const usize, z: Tensor(Q), g: Tensor(Q), b: u32, q: u32) !Result {
    if (q == 0) return error.InvalidPrecision;
    if (!z.sameShape(g)) return error.InvalidShape;
    var residual = try t.dense(Q, a);
    defer residual.deinit();
    if (!residual.sameShape(z)) return error.InvalidShape;
    var error2 = Q.zero;
    for (residual.data, z.data, g.data) |*v, x, h| {
        if (!x.multiple(2, -@as(i64, b))) return error.DenominatorExceeded;
        if (!h.multiple(2, q)) return error.NotDivisible;
        v.* = try v.sub(try x.add(h));
        error2 = try error2.add(try v.mul(v.*));
    }
    const eps2 = try error2.div(Q.int(try t.supportSize()));
    if (eps2.order(Q.one) != .lt) return error.InapplicableBound;
    var e = try residual.flatten(a, left);
    defer e.deinit();
    var blocks = try Blocks.init(a, t, left);
    defer blocks.deinit();
    const r = blocks.r;
    var min: Q = undefined;
    var ri: usize = 0;
    var ci: usize = 0;
    for (0..blocks.rows.len / r) |i| for (0..blocks.cols.len / r) |j| {
        var norm2 = Q.zero;
        for (blocks.rows[i * r ..][0..r]) |row| for (blocks.cols[j * r ..][0..r]) |col| {
            const x = e.get(row, col);
            norm2 = try norm2.add(try x.mul(x));
        };
        if ((i == 0 and j == 0) or norm2.order(min) == .lt) {
            min = norm2;
            ri = i;
            ci = j;
        }
    };
    if (min.order(try eps2.mul(Q.int(r))) == .gt) return error.InvalidBlock;
    var perturbed = try Matrix(Q).identity(a, r);
    defer perturbed.deinit();
    for (blocks.rows[ri * r ..][0..r], 0..) |row, i| for (blocks.cols[ci * r ..][0..r], 0..) |col, j| {
        perturbed.set(i, j, try perturbed.get(i, j).sub(e.get(row, col)));
    };
    var pivots = try perturbed.pivots(a);
    defer pivots.deinit();
    const s = pivots.count;
    if (s == 0 or Q.int(r - s).order(min) == .gt) return error.InvalidMinor;
    var minor = try pivots.minor(a, perturbed);
    defer minor.deinit();
    const det = try minor.determinant(a);
    const ord = try nf.valuation(det, 2) orelse return error.InvalidMinor;
    const rank = try z.cutRank(a, left);
    const numerator = @as(i128, q) * s - ord;
    const lower = if (numerator <= 0) 0 else math.cast(usize, try math.divCeil(i128, numerator, @as(i128, q) + b)) orelse return error.Overflow;
    if (lower > rank) return error.InvalidMinor;
    // Compute 1-ε² exactly before conversion, even very close to one.
    const remain = (try Q.one.sub(eps2)).toFloat();
    const loss = math.log1p(@sqrt(eps2.toFloat() / remain)) / math.ln2;
    const uniform = remain * @as(f64, @floatFromInt(r)) * ((@as(f64, @floatFromInt(q)) - loss) / @as(f64, @floatFromInt(@as(u64, q) + b)));
    return .{ .target_rank = r, .rank = rank, .perturbed_rank = s, .block_row = ri, .block_col = ci, .epsilon_squared = eps2, .block_error_squared = min, .determinant = det, .valuation = ord, .minor_lower = lower, .uniform_lower = @max(1, uniform) };
}
test "select an undamaged identity block with internal labels and repeated readers" {
    const a = std.testing.allocator;
    const t = shared.Target{ .sites = 4, .labels = &.{ .{ .sites = &.{ 0, 1 }, .dim = 2 }, .{ .sites = &.{ 0, 1, 2 }, .dim = 3 }, .{ .sites = &.{ 2, 3 }, .dim = 2 } } };
    const left = &[_]usize{ 1, 0 };
    var z = try t.dense(Q, a);
    defer z.deinit();
    var g = try Tensor(Q).init(a, z.dims);
    defer g.deinit();
    var blocks = try Blocks.init(a, t, left);
    defer blocks.deinit();
    var y = try z.flatten(a, left);
    defer y.deinit();
    for (blocks.rows, 0..) |row, i| for (blocks.cols, 0..) |col, j| {
        try std.testing.expectEqual(if (i % 3 == j % 3) Q.one else Q.zero, y.get(row, col));
    };
    z.data[0] = Q.zero;
    z.data[1] = try Q.init(1, 4);
    g.data[2] = Q.int(128);
    z.data[2] = try z.data[2].sub(g.data[2]);
    const proof = try inspect(a, t, left, z, g, 2, 7);
    try std.testing.expectEqual(3, proof.target_rank);
    try std.testing.expectEqual(Q.zero, proof.block_error_squared);
    try std.testing.expectEqual(3, proof.minor_lower);
    try std.testing.expectEqual(try Q.init(17, 192), proof.epsilon_squared);
    try std.testing.expectError(error.DenominatorExceeded, inspect(a, t, left, z, g, 1, 7));
}
test "minor witness works with deficient rank and pivot row swaps" {
    const a = std.testing.allocator;
    const t = shared.Target{ .sites = 2, .labels = &.{.{ .sites = &.{ 0, 1 }, .dim = 3 }} };
    var z = try t.dense(Q, a);
    defer z.deinit();
    var g = try Tensor(Q).init(a, z.dims);
    defer g.deinit();
    z.data[0] = Q.zero;
    z.data[3] = try Q.init(1, 2);
    const p = try inspect(a, t, &.{0}, z, g, 1, 5);
    try std.testing.expectEqual(2, p.perturbed_rank);
    try std.testing.expectEqual(2, p.rank);
    try std.testing.expectEqual(-1, p.valuation);
    try std.testing.expectEqual(2, p.minor_lower);
    try std.testing.expectEqual(try Q.init(1, 2), p.determinant);
}
