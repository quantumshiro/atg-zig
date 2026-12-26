//! B.1 on a line. The expectation is the ordinate at zero plus a
//! logistic call premium for each slope change. An explicit hull
//! certificate allows the omitted basis lines to be checked again.
const std = @import("std");
const math = std.math;
const exterior = @import("exterior.zig");
const Allocator = std.mem.Allocator;
const finite = @import("algebra.zig").Ops(f64).check;

/// Wide coefficients avoid overflowing f64 on differences of large
/// slopes, and keep intersection tests separate from transcendental calls.
pub const Line = struct {
    m: f128,
    t: f128,
    basis: usize,

    fn from(b: exterior.Bases, x: []const f64, t: []const f64, i: usize) Line {
        var value = Line{ .m = 0, .t = 0, .basis = i };
        for (b.basis(i)) |j| {
            value.m += x[j];
            value.t += t[j];
        }
        return value;
    }

    fn less(_: void, x: Line, y: Line) bool {
        if (x.m != y.m) return x.m < y.m;
        if (x.t != y.t) return x.t > y.t;
        return x.basis < y.basis;
    }

    pub fn crossing(x: Line, y: Line) !f128 {
        if (!(x.m < y.m)) return error.InvalidCertificate;
        const z = (x.t - y.t) / (y.m - x.m);
        if (!math.isFinite(z)) return error.NonFinite;
        return z;
    }

    /// The line is dominated for every z if its coefficient pair lies
    /// below the chord from x to y, or it is below x at the same slope.
    pub fn below(self: Line, x: Line, y: Line) bool {
        if (x.m == self.m) return self.t <= x.t;
        if (self.m < x.m or y.m < self.m) return false;
        if (y.m == self.m) return self.t <= y.t;
        return (self.t - x.t) * (y.m - x.m) <= (self.m - x.m) * (y.t - x.t);
    }
};

fn validate(b: exterior.Bases, x: []const f64, t: []const f64) !void {
    if (x.len != b.columns or t.len != b.columns) return error.InvalidShape;
    for (x, t) |q, r| {
        _ = try finite(q);
        _ = try finite(r);
    }
    if (b.count() == 0) return error.NotSpanning;
}

fn softplusNegative(value: f128) f128 {
    const z: f64 = @floatCast(@abs(value));
    if (z <= 512) return math.log1p(@exp(-z));
    // Above 512 the quadratic remainder is far below f64 precision.
    // Square in f128 before multiplying by potentially very large slopes.
    const t: f128 = @exp(-z / 2);
    return t * t;
}

pub const Envelope = struct {
    allocator: Allocator,
    lines: []Line,

    pub fn deinit(self: *Envelope) void {
        self.allocator.free(self.lines);
        self.* = undefined;
    }

    /// Enumerate basis lines and discard parallel, hidden and redundant
    /// lines in a single scan after sorting by slope.
    pub fn init(a: Allocator, b: exterior.Bases, x: []const f64, t: []const f64) !Envelope {
        try validate(b, x, t);
        const lines = try a.alloc(Line, b.count());
        errdefer a.free(lines);
        for (lines, 0..) |*l, i| l.* = Line.from(b, x, t, i);
        std.mem.sort(Line, lines, {}, Line.less);
        var n: usize = 0;
        for (lines) |l| {
            if (n > 0 and l.m == lines[n - 1].m) continue;
            while (n >= 2 and lines[n - 1].below(lines[n - 2], l)) n -= 1;
            lines[n] = l;
            n += 1;
        }
        return .{ .allocator = a, .lines = try a.realloc(lines, n) };
    }

    /// For a discarded slope check the chord between its neighbors.
    pub fn dominates(self: Envelope, x: Line) bool {
        if (self.lines.len == 0 or x.m < self.lines[0].m) return false;
        var i: usize = 0;
        var j = self.lines.len;
        while (j - i > 1) {
            const mid = i + (j - i) / 2;
            if (self.lines[mid].m <= x.m) i = mid else j = mid;
        }
        return x.below(self.lines[i], self.lines[@min(j, self.lines.len - 1)]);
    }

    /// Check against the source bases without sorting or rebuilding the
    /// hull. Like construction, the check uses floating-point arithmetic.
    pub fn verify(self: Envelope, b: exterior.Bases, x: []const f64, t: []const f64) !void {
        try validate(b, x, t);
        if (self.lines.len == 0) return error.InvalidCertificate;
        for (self.lines, 0..) |l, i| {
            if (l.basis >= b.count()) return error.InvalidCertificate;
            const expected = Line.from(b, x, t, l.basis);
            if (l.m != expected.m or l.t != expected.t) return error.InvalidCertificate;
            if (i > 0 and !(self.lines[i - 1].m < l.m)) return error.InvalidCertificate;
            if (i > 1 and self.lines[i - 1].below(self.lines[i - 2], l)) return error.InvalidCertificate;
        }
        for (0..b.count()) |i| {
            if (!self.dominates(Line.from(b, x, t, i))) return error.InvalidCertificate;
        }
    }

    pub fn at(self: Envelope, z: f64) !f64 {
        _ = try finite(z);
        if (self.lines.len == 0) return error.InvalidCertificate;
        var best: f128 = -math.inf(f128);
        for (self.lines) |l| best = @max(best, l.t + l.m * z);
        return finite(@floatCast(best));
    }

    /// E[max_B (m_B Z + t_B)] with Z standard logistic.
    pub fn integral(self: Envelope) !f64 {
        if (self.lines.len == 0) return error.InvalidCertificate;
        var top = self.lines[0].t;
        var premium: f128 = 0;
        for (self.lines[1..], 0..) |y, i| {
            top = @max(top, y.t);
            const x = self.lines[i];
            premium += (y.m - x.m) * softplusNegative(try x.crossing(y));
        }
        return finite(@floatCast(top + premium));
    }
};

test "B.1 certified line envelope handles duplicates, chords and crossings" {
    const t = std.testing;
    const a = t.allocator;
    var v = try @import("matrix.zig").Matrix(i64).fromSlice(a, 1, 6, &.{ 1, 1, 1, 1, 1, 1 });
    defer v.deinit();
    var b = try exterior.Bases.init(i64, a, v);
    defer b.deinit();
    const slopes = [_]f64{ -2, -1, 0, 1, 2, 2 };
    const scores = [_]f64{ 0, 1, 2, 0, 0, -1 };
    var hull = try Envelope.init(a, b, &slopes, &scores);
    defer hull.deinit();
    try hull.verify(b, &slopes, &scores);
    try t.expectEqual(3, hull.lines.len);
    try t.expectEqual(-1.0, try hull.lines[0].crossing(hull.lines[1]));
    try t.expectEqual(1.0, try hull.lines[1].crossing(hull.lines[2]));
    const exact = 2 + 4 * math.log1p(@exp(@as(f64, -1)));
    try t.expectApproxEqAbs(exact, try hull.integral(), 1e-14);
    try t.expectEqual(6.0, try hull.at(-3));
    try t.expectEqual(2.0, try hull.at(0));
    try t.expect(!hull.dominates(.{ .m = 1, .t = 2, .basis = 0 }));
    hull.lines[1].t += 1;
    try t.expectError(error.InvalidCertificate, hull.verify(b, &slopes, &scores));
    hull.lines[1].t -= 1;
    try t.expectError(error.InvalidCertificate, hull.verify(b, &slopes, &.{ 0, 1, 2, 2, 0, -1 }));
}

test "B.1 line integration avoids intermediate slope overflow" {
    const t = std.testing;
    const a = t.allocator;
    var v = try @import("matrix.zig").Matrix(i64).fromSlice(a, 1, 2, &.{ 1, 1 });
    defer v.deinit();
    var b = try exterior.Bases.init(i64, a, v);
    defer b.deinit();
    var h = try Envelope.init(a, b, &.{ -1e308, 1e308 }, &.{ -1e308, -1e308 });
    defer h.deinit();
    try t.expectApproxEqRel(@as(f64, (2 * math.ln2 - 1) * 1e308), try h.integral(), 1e-14);
    try t.expectError(error.NonFinite, Envelope.init(a, b, &.{ math.nan(f64), 1 }, &.{ 0, 0 }));
}
