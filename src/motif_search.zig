//! Use §5.10 finite template search directly on the fixed six-point graph.
//! Every product wire tensor is built from edge multiplicities. The
//! resulting signed rows and coordinate corrections are checked again by
//! the independent §10.2 evaluator before being returned to the caller.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const book = @import("motif_book.zig");
const energy = @import("energy.zig");
const six = energy.six;
const shared = @import("shared.zig");
const template = @import("template.zig");
const search = template.search;
const Tensor = @import("tensor.zig").Tensor(i64);
const Matrix = @import("matrix.zig").Matrix(i64);
const layout = @import("layout.zig");

pub const Candidate = struct {
    /// Multiplicity of each supply field in the concatenated word.
    widths: [8]usize,
    /// Number of alternatives used to form this word.
    width: u32,
    local: book.Dense,
};

pub const Problem = struct {
    direction: [2]usize,
    candidates: []const Candidate,
    budget: template.Budget,
};

pub const Limits = struct {
    /// Total dense input cells and linear system entries for search.
    cells: usize = 1 << 20,
    solver: search.Limits = .{},
    replay: book.Limits = .{},
};

fn charge(left: *usize, n: usize) !void {
    if (n > left.*) return error.CellLimit;
    left.* -= n;
}

fn tensor(a: A, shape: []const energy.Edge, widths: []const usize, left: *usize) !Tensor {
    const labels = try a.alloc(shared.Label, shape.len);
    var cells: usize = 1;
    for (shape, widths, labels) |e, n, *l| {
        const size = try book.power(n);
        cells = try math.mul(usize, cells, try math.mul(usize, size, size));
        l.* = .{ .sites = try a.dupe(usize, &.{ e.u, e.v }), .dim = size };
    }
    try charge(left, cells);
    return (shared.Target{ .sites = 6, .labels = labels }).dense(i64, a);
}

fn derive(a: A, mem: A, m: usize, den: usize, p: Problem, left: *usize, limits: Limits) !book.Definition {
    if (p.budget.width != m / den) return error.WrongPower;
    const r = try p.budget.range();
    if (p.direction[0] > den or p.direction[1] > den) return error.InvalidDirection;
    const widths = [2]usize{ p.direction[0] * (m / den), p.direction[1] * (m / den) };
    const demand = try tensor(mem, &six.demand, &widths, left);
    try charge(left, try math.mul(usize, demand.data.len, p.candidates.len));
    const rows = try mem.alloc(search.Row, p.candidates.len);
    for (p.candidates, rows) |in, *row| {
        const source = try tensor(mem, &six.supply, &in.widths, left);
        const local = try mem.alloc(Matrix, 6);
        for (in.local, local, demand.dims, source.dims) |data, *out, h, w| {
            if (data.len != try math.mul(usize, h, w)) return error.InvalidShape;
            try charge(left, data.len);
            out.* = try Matrix.init(mem, h, w);
            for (out.data, data) |*v, z| v.* = z;
        }
        row.* = .{ .source = source, .width = in.width, .local = local };
    }
    var proof = try search.solve(a, demand, rows, p.budget, limits.solver);
    defer proof.deinit();
    try proof.verify(a, demand, rows, p.budget);
    const count = try math.add(usize, proof.terms.len, try math.add(usize, proof.high.len, proof.low.len));
    try charge(left, count);
    const terms = try mem.alloc(book.Term, count);
    for (proof.terms, 0..) |step, i| {
        const candidate = p.candidates[step.row];
        var dense = candidate.local;
        if (step.sign < 0) {
            try charge(left, dense[0].len);
            const signed = try mem.dupe(i8, dense[0]);
            for (signed) |*v| v.* = -v.*;
            dense[0] = signed;
        }
        terms[i] = .{ .exponent = step.exponent, .widths = candidate.widths, .maps = .{ .dense = dense } };
    }
    var n = proof.terms.len;
    for ([_][]const template.Correction{ proof.high, proof.low }, 0..) |stream, j| {
        for (stream) |digit| {
            var coords: [6]usize = undefined;
            try layout.decode(demand.dims, digit.index, &coords);
            var dense: book.Dense = undefined;
            for (&dense, demand.dims, coords, 0..) |*dst, size, pos, k| {
                try charge(left, size);
                const v = try mem.alloc(i8, size);
                @memset(v, 0);
                v[pos] = if (k == 0) digit.sign else 1;
                dst.* = v;
            }
            terms[n] = .{ .class = if (j == 0) .high else .low, .exponent = digit.exponent, .maps = .{ .dense = dense } };
            n += 1;
        }
    }
    return .{ .direction = p.direction, .terms = terms, .precision = p.budget, .selector_bits = math.log2_int_ceil(usize, try math.add(usize, proof.terms.len, 2)), .correction_bits = r.error_bits };
}

pub fn solve(a: A, m: usize, den: usize, problems: []const Problem, limits: Limits) !book.Book {
    if (den == 0 or m == 0 or m % den != 0) return error.InvalidDenominator;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const mem = arena.allocator();
    var left = limits.cells;
    try charge(&left, problems.len);
    const defs = try mem.alloc(book.Definition, problems.len);
    for (problems, defs) |p, *def| def.* = try derive(a, mem, m, den, p, &left, limits);
    return book.Book.init(a, m, den, defs, limits.replay);
}

test "solve a six-point restriction with both correction streams and replay the maps" {
    const a = t.allocator;
    // A receives (requested AB,AC,AM). Three AM values survive on the
    // diagonal and sixteen at row 1, column 0. C relays AC to BC.
    var map: [64]i8 = undefined;
    for (&map, 0..) |*v, i| v.* = @intFromBool(if (i / 32 == (i / 16) % 2) i % 16 < 3 else i >= 32);
    const eq: []const i8 = &.{ 1, 0, 0, 1 };
    const row = Candidate{ .width = 1, .widths = .{ 1, 4, 0, 0, 1, 0, 0, 0 }, .local = .{ &map, eq, eq, &.{1}, &@as([16]i8, @splat(1)), &.{1} } };
    const p = Problem{ .direction = .{ 1, 0 }, .candidates = &.{row}, .budget = .{ .width = 1, .low = 1, .high = 1, .extra = 2, .selector_bits = 1 } };
    var b = try solve(a, 1, 1, &.{p}, .{});
    defer b.deinit();
    const kinds = b.menu.entries[0].catalog.kinds;
    var counts = [_]usize{ 0, 0, 0 };
    for (kinds) |k| counts[@intFromEnum(k.class)] += 1;
    try t.expectEqual([3]usize{ 2, 2, 2 }, counts);
    try t.expectEqual(2, b.menu.entries[0].catalog.selector_bits);
    try t.expectEqual(2, b.menu.entries[0].catalog.correction_bits);
    try t.expectError(error.CellLimit, solve(a, 1, 1, &.{p}, .{ .cells = 3000 }));
    try t.expectError(error.WrongPower, solve(a, 2, 1, &.{p}, .{}));
}
