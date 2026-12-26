//! Matrix products with copied outputs (§17). All specification slices and
//! supplied matrices are borrowed. Matrices act on column vectors.
const std = @import("std");
const math = std.math;
const alg = @import("algebra.zig");
const Tensor = @import("tensor.zig").Tensor;
const Matrix = @import("matrix.zig").Matrix;
const layout = @import("layout.zig");
const Allocator = std.mem.Allocator;
fn times(x: usize, y: usize) !usize {
    return math.mul(usize, x, y);
}
fn matrixShape(m: anytype) !void {
    if (m.data.len != try times(m.rows, m.cols)) return error.InvalidShape;
}

pub const routed = @import("circuit_router.zig");
pub const polynomial = @import("circuit_poly.zig");
pub const scale = @import("circuit_scale.zig");

test {
    _ = scale;
}

pub const Phase = enum { A, B };

pub fn Circuit(comptime K: type) type {
    const M = Matrix(K);
    return struct {
        const Self = @This();
        pub const Step = struct { matrix: M, copy_factor: usize };
        factors: []const usize,
        input: M,
        steps: []const Step,
        output: M,
        pub fn validate(self: Self) !void {
            try matrixShape(self.input);
            try matrixShape(self.output);
            const d = try layout.size(self.factors);
            if (self.input.rows != d or self.output.cols != d or self.input.cols == 0 or self.output.rows == 0) return error.InvalidShape;
            for (self.steps) |s| {
                try matrixShape(s.matrix);
                if (s.matrix.rows != d or s.matrix.cols != d) return error.InvalidShape;
                if (s.copy_factor >= self.factors.len or self.factors[s.copy_factor] < 2) return error.InvalidProjection;
            }
        }
        pub fn slice(self: Self, a: Allocator, ys: []const usize) !M {
            try self.validate();
            if (ys.len != self.steps.len) return error.InvalidShape;
            var x = try self.input.clone(a);
            defer x.deinit();
            for (self.steps, ys) |step, y| {
                const d = self.factors[step.copy_factor];
                if (y >= d) return error.InvalidIndex;
                const stride = try layout.size(self.factors[step.copy_factor + 1 ..]);
                const next = try step.matrix.mul(a, x);
                x.deinit();
                x = next;
                for (0..x.rows) |i| if (i / stride % d != y) {
                    @memset(x.row(i), alg.Ops(K).zero);
                };
            }
            return self.output.mul(a, x);
        }
        /// Site order [input, output, y₁, ..., yᵣ]. Each output axis is
        /// independent, even when two steps copy the same coordinate.
        pub fn tensor(self: Self, a: Allocator) !Tensor(K) {
            try self.validate();
            const dims = try a.alloc(usize, try math.add(usize, self.steps.len, 2));
            defer a.free(dims);
            dims[0] = self.input.cols;
            dims[1] = self.output.rows;
            for (self.steps, dims[2..]) |s, *d| d.* = self.factors[s.copy_factor];
            var out = try Tensor(K).init(a, dims);
            errdefer out.deinit();
            const word = try a.alloc(usize, self.steps.len);
            defer a.free(word);
            const count = try layout.size(dims[2..]);
            for (0..count) |i| {
                try layout.decode(dims[2..], i, word);
                var mat = try self.slice(a, word);
                defer mat.deinit();
                for (0..mat.rows) |row| for (mat.row(row), 0..) |x, col| {
                    out.data[(col * mat.rows + row) * count + i] = x;
                };
            }
            return out;
        }
    };
}
/// X_y in (17.1) in the same site order as Circuit.tensor.
pub fn target(comptime K: type, a: Allocator, h: usize, outputs: []const usize) !Tensor(K) {
    const n = try layout.size(outputs);
    if (h == 0) return error.InvalidDimension;
    const endpoint = try times(h, n);
    const dims = try a.alloc(usize, try math.add(usize, 2, outputs.len));
    defer a.free(dims);
    dims[0] = endpoint;
    dims[1] = endpoint;
    @memcpy(dims[2..], outputs);
    const out = try Tensor(K).init(a, dims);
    for (0..endpoint) |i| out.data[(i * endpoint + i) * n + i % n] = alg.Ops(K).one;
    return out;
}

/// Add two mixed-radix words independently at each digit, without carry.
pub fn translate(dims: []const usize, x: usize, mask: usize) !usize {
    const d = try layout.size(dims);
    if (x >= d or mask >= d) return error.InvalidIndex;
    var i = dims.len;
    var u = x;
    var v = mask;
    var r: usize = 0;
    var stride: usize = 1;
    while (i > 0) {
        i -= 1;
        const m = dims[i];
        const c: usize = @intCast((@as(u128, u % m) + v % m) % m);
        r += stride * c;
        stride *= m;
        u /= m;
        v /= m;
    }
    return r;
}

/// Memory basis [C,D,E,F,k,aux...]. The mask entries are packed words.
/// Array indices for μ,ν are k*C+c and (k*C+c)*D+d, respectively.
pub const Memory = struct {
    c: usize = 1,
    d: usize = 1,
    e: []const usize = &.{},
    f: []const usize = &.{},
    slots: usize = 1,
    aux: []const usize,
    mu: []const usize = &.{},
    nu: []const usize = &.{},

    pub fn factors(m: Memory, a: Allocator) ![]usize {
        const dims = try a.alloc(usize, try math.add(usize, m.aux.len, 5));
        errdefer a.free(dims);
        dims[0..5].* = .{ m.c, m.d, try layout.size(m.e), try layout.size(m.f), m.slots };
        @memcpy(dims[5..], m.aux);
        _ = try layout.size(dims);
        return dims;
    }
    pub const Shape = struct { count: usize, width: usize, total: usize };
    pub fn shape(m: Memory, phase: Phase) !Shape {
        const e = try layout.size(m.e);
        const f = try layout.size(m.f);
        const aux = try layout.size(m.aux);
        const total = try layout.size(&.{ m.c, m.d, e, f, m.slots, aux });
        if (phase == .B) return .{ .count = m.c * e, .width = m.slots * aux, .total = total };
        if (m.mu.len != 0 and m.mu.len != m.slots * m.c) return error.InvalidMask;
        if (m.nu.len != 0 and m.nu.len != m.slots * m.c * m.d) return error.InvalidMask;
        for (m.mu) |v| if (v >= e) return error.InvalidMask;
        for (m.nu) |v| if (v >= f) return error.InvalidMask;
        return .{ .count = m.slots * e * f, .width = aux, .total = total };
    }
    /// A read is specified by a flat list of independent square blocks.
    /// Repeated instances use the very same variables at every assignment.
    pub fn read(m: Memory, comptime K: type, a: Allocator, phase: Phase, blocks: []const K) !Matrix(K) {
        const s = try m.shape(phase);
        if (blocks.len != try layout.size(&.{ s.count, s.width, s.width })) return error.InvalidShape;
        const es = try layout.size(m.e);
        const fs = try layout.size(m.f);
        var out = try Matrix(K).init(a, s.total, s.total);
        errdefer out.deinit();
        for (0..s.total / s.width) |index| {
            const k = if (phase == .A) index % m.slots else 0;
            const ctrl = if (phase == .A) index / m.slots else index;
            const f = ctrl % fs;
            const e = (ctrl / fs) % es;
            const d = ctrl / fs / es % m.d;
            const c = ctrl / fs / es / m.d;
            const id = if (phase == .B) c * es + e else blk: {
                const key = k * m.c + c;
                const u = try translate(m.e, e, if (m.mu.len == 0) 0 else m.mu[key]);
                const v = try translate(m.f, f, if (m.nu.len == 0) 0 else m.nu[key * m.d + d]);
                break :blk (k * es + u) * fs + v;
            };
            const start = index * s.width;
            for (0..s.width) |row| {
                const src = (id * s.width + row) * s.width;
                @memcpy(out.row(start + row)[start..][0..s.width], blocks[src..][0..s.width]);
            }
        }
        return out;
    }
};

pub const Size = struct {
    degree: usize,
    log_l1_upper: f64,
    max_relative_rank: f64,
    b_a: f64,
    b_b: f64,
    variables: usize,
};
fn groupBits(dims: []const usize) f64 {
    var result: f64 = 0;
    for (dims) |d| result += logSize(d);
    return result;
}
fn logSize(n: usize) f64 {
    return @log2(@as(f64, @floatFromInt(n)));
}

/// A parameterization of the polynomial certificate, with entry variables
/// for each read block, the two rectangular endpoints and both factors of
/// every correction. The inner dimensions cap the ranks uniformly.
pub fn Presentation(comptime K: type) type {
    const M = Matrix(K);
    const Basic = Circuit(K);
    return struct {
        const Self = @This();
        pub const Step = struct {
            phase: Phase,
            copy_aux: usize,
            blocks: []const K,
            correction: ?M.Factorization = null,
        };
        memory: Memory,
        input: M,
        output: M,
        steps: []const Step,
        pub fn size(self: Self) !Size {
            try matrixShape(self.input);
            try matrixShape(self.output);
            const dim = (try self.memory.shape(.A)).total;
            if (self.input.rows != dim or self.output.cols != dim or self.input.cols == 0 or self.output.rows == 0) return error.InvalidShape;
            var s: Size = .{ .degree = 2, .log_l1_upper = logSize(dim), .max_relative_rank = 0, .b_a = 0, .b_b = 0, .variables = try math.add(usize, self.input.data.len, self.output.data.len) };
            var prior = Phase.A;
            for (self.steps) |step| {
                if (prior == .B and step.phase == .A) return error.InvalidPhase;
                prior = step.phase;
                const sh = try self.memory.shape(step.phase);
                if (step.blocks.len != try layout.size(&.{ sh.count, sh.width, sh.width })) return error.InvalidShape;
                if (step.copy_aux >= self.memory.aux.len or self.memory.aux[step.copy_aux] < 2) return error.InvalidProjection;
                const b = logSize(self.memory.aux[step.copy_aux]);
                if (step.phase == .A) s.b_a += b else s.b_b += b;
                s.variables = try math.add(usize, s.variables, step.blocks.len);
                s.degree = try math.add(usize, s.degree, 1);
                s.log_l1_upper += logSize(dim);
                if (step.correction) |f| {
                    try matrixShape(f.u);
                    try matrixShape(f.v);
                    const rank = f.u.cols;
                    if (rank > dim or f.u.rows != dim or f.v.cols != dim or f.v.rows != rank) return error.InvalidShape;
                    s.variables = try math.add(usize, s.variables, try math.add(usize, f.u.data.len, f.v.data.len));
                    s.max_relative_rank = @max(s.max_relative_rank, @as(f64, @floatFromInt(rank)) / @as(f64, @floatFromInt(dim)));
                    s.log_l1_upper += math.log1p(@as(f64, @floatFromInt(rank))) / math.ln2;
                    if (rank > 0) s.degree = try math.add(usize, s.degree, 1);
                }
            }
            return s;
        }
        pub fn evaluate(self: Self, a: Allocator) !Tensor(K) {
            _ = try self.size();
            const factors = try self.memory.factors(a);
            defer a.free(factors);
            const steps = try a.alloc(Basic.Step, self.steps.len);
            defer a.free(steps);
            var used: usize = 0;
            defer for (steps[0..used]) |*step| step.matrix.deinit();
            for (self.steps, steps) |s, *step| {
                step.* = .{ .matrix = try self.memory.read(K, a, s.phase, s.blocks), .copy_factor = 5 + s.copy_aux };
                used += 1;
                if (s.correction) |f| {
                    var uv = try f.u.mul(a, f.v);
                    defer uv.deinit();
                    for (step.matrix.data, uv.data) |*x, y| x.* = try alg.Ops(K).add(x.*, y);
                }
            }
            const c: Basic = .{ .factors = factors, .input = self.input, .output = self.output, .steps = steps };
            return c.tensor(a);
        }
    };
}

test "matrix slice formula copies two factors exactly as the shared labels" {
    const a = std.testing.allocator;
    const B = Circuit(i64);
    var id = try Matrix(i64).identity(a, 12);
    defer id.deinit();
    const c: B = .{ .factors = &.{ 2, 2, 3 }, .input = id, .steps = &.{ .{ .matrix = id, .copy_factor = 1 }, .{ .matrix = id, .copy_factor = 2 } }, .output = id };
    var x = try c.tensor(a);
    defer x.deinit();
    var t = try target(i64, a, 2, &.{ 2, 3 });
    defer t.deinit();
    try std.testing.expect(x.eql(t));
    try std.testing.expectEqual(12, x.supportSize());
    try std.testing.expectError(error.InvalidIndex, c.slice(a, &.{ 2, 0 }));
}
test "cyclic translations, tied block inputs and slots mixed in phase B" {
    const a = std.testing.allocator;
    try std.testing.expectEqual(0, try translate(&.{ 2, 3 }, 5, 4));
    const m: Memory = .{ .c = 2, .d = 2, .e = &.{2}, .f = &.{2}, .slots = 2, .aux = &.{1}, .mu = &.{ 0, 1, 0, 0 }, .nu = &.{ 1, 0, 1, 0, 0, 1, 0, 1 } };
    var p = try m.read(i64, a, .A, &.{ 0, 1, 2, 3, 4, 5, 6, 7 });
    defer p.deinit();
    try std.testing.expectEqual(1, p.get(0, 0));
    try std.testing.expectEqual(3, p.get(16, 16));
    try std.testing.expectEqual(4, p.get(1, 1));
    var q = try m.read(i64, a, .B, &.{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 });
    defer q.deinit();
    try std.testing.expectEqual(1, q.get(0, 1));
    try std.testing.expectEqual(1, q.get(10, 11));
    try std.testing.expectEqual(9, q.get(16, 17));
    try std.testing.expectEqual(0, q.get(16, 18));
}
test "parameterized read correction and no leakage from the output projector" {
    const a = std.testing.allocator;
    const Q = alg.Rational;
    const M = Matrix(Q);
    const P = Presentation(Q);
    var id = try M.identity(a, 2);
    defer id.deinit();
    var correction = try M.fromSlice(a, 2, 2, &.{ Q.zero, Q.one, Q.zero, Q.zero });
    defer correction.deinit();
    var factors = try correction.rankFactor(a, 0);
    defer factors.deinit();
    const spec: P = .{ .memory = .{ .aux = &.{2} }, .input = id, .output = id, .steps = &.{.{ .phase = .B, .copy_aux = 0, .blocks = id.data, .correction = factors }} };
    const s = try spec.size();
    try std.testing.expectEqual(4, s.degree);
    try std.testing.expectEqual(16, s.variables);
    try std.testing.expectEqual(0.5, s.max_relative_rank);
    var y = try spec.evaluate(a);
    defer y.deinit();
    try std.testing.expectEqual(Q.one, try y.get(&.{ 1, 0, 0 }));
    try std.testing.expectEqual(Q.zero, try y.get(&.{ 1, 0, 1 }));
    try std.testing.expectEqual(3, y.supportSize());
}

pub const Audit = struct {
    certificate: Size,
    paths: usize,
    entries: usize,
    target_matches: bool,
};

/// Reference evaluation of one scalar transition without constructing a
/// dense read or multiplying U and V as matrices. Both words use C,D,E,F,k,aux.
fn transition(comptime K: type, m: Memory, s: Presentation(K).Step, x: []const usize, y: []const usize, i: usize, j: usize) !K {
    const R = alg.Ops(K);
    var z = R.zero;
    if (std.mem.eql(usize, x[0..4], y[0..4]) and (s.phase == .B or x[4] == y[4])) {
        const aux = try layout.size(m.aux);
        const es = try layout.size(m.e);
        const fs = try layout.size(m.f);
        const width = if (s.phase == .B) m.slots * aux else aux;
        var id = x[0] * es + x[2];
        if (s.phase == .A) {
            const key = x[4] * m.c + x[0];
            const e = try translate(m.e, x[2], if (m.mu.len == 0) 0 else m.mu[key]);
            const f = try translate(m.f, x[3], if (m.nu.len == 0) 0 else m.nu[key * m.d + x[1]]);
            id = (x[4] * es + e) * fs + f;
        }
        z = s.blocks[(id * width + i % width) * width + j % width];
    }
    if (s.correction) |uv| {
        for (0..uv.u.cols) |k| z = try R.add(z, try R.mul(uv.u.get(i, k), uv.v.get(k, j)));
    }
    return z;
}

/// Enumerate all memory histories once, depositing each path into its
/// observed output word. Intended for small exact instances. max_paths
/// counts memory histories before the two external axes are summed.
pub fn paths(comptime K: type, a: Allocator, p: Presentation(K), max_paths: usize) !Tensor(K) {
    _ = try p.size();
    const R = alg.Ops(K);
    const dim = p.input.rows;
    const n = try math.add(usize, p.steps.len, 1);
    const count = try math.powi(usize, dim, n);
    if (count > max_paths) return error.PathBudgetExceeded;
    const factors = try p.memory.factors(a);
    defer a.free(factors);
    const x = try a.alloc(usize, factors.len);
    defer a.free(x);
    const y = try a.alloc(usize, factors.len);
    defer a.free(y);
    const dims = try a.alloc(usize, try math.add(usize, n, 1));
    defer a.free(dims);
    dims[0] = p.input.cols;
    dims[1] = p.output.rows;
    for (p.steps, dims[2..]) |s, *d| d.* = p.memory.aux[s.copy_aux];
    const words = try layout.size(dims[2..]);
    var out = try Tensor(K).init(a, dims);
    errdefer out.deinit();
    for (0..count) |history| {
        var rest = history / dim;
        const first = history % dim;
        var last = first;
        var weight = R.one;
        var word: usize = 0;
        try layout.decode(factors, first, x);
        for (p.steps, dims[2..]) |s, d| {
            const next = rest % dim;
            rest /= dim;
            try layout.decode(factors, next, y);
            word = word * d + y[5 + s.copy_aux];
            weight = try R.mul(weight, try transition(K, p.memory, s, x, y, next, last));
            @memcpy(x, y);
            last = next;
            if (R.eql(weight, R.zero)) break;
        }
        if (R.eql(weight, R.zero)) continue;
        for (0..dims[0]) |j| for (0..dims[1]) |i| {
            const u = try R.mul(p.output.get(i, last), try R.mul(weight, p.input.get(first, j)));
            const dst = &out.data[(j * dims[1] + i) * words + word];
            dst.* = try R.add(dst.*, u);
        };
    }
    return out;
}

/// Check every slice against the independent path expansion and, separately,
/// report whether the circuit computes the identity with copied labels (17.1).
pub fn audit(comptime K: type, a: Allocator, p: Presentation(K), h: usize, max_paths: usize) !Audit {
    var reference = try paths(K, a, p, max_paths);
    defer reference.deinit();
    var actual = try p.evaluate(a);
    defer actual.deinit();
    if (!reference.eql(actual)) return error.PathMismatch;
    const n = try layout.size(actual.dims[2..]);
    const width = try times(h, n);
    var ok = h != 0 and width == actual.dims[0] and width == actual.dims[1];
    if (ok) {
        var goal = try target(K, a, h, actual.dims[2..]);
        defer goal.deinit();
        ok = goal.eql(actual);
    }
    return .{ .certificate = try p.size(), .entries = actual.data.len, .paths = try math.powi(usize, p.input.rows, p.steps.len + 1), .target_matches = ok };
}

test "two-phase history sum verifies every entry and detects a changed read" {
    const t = std.testing;
    const a = t.allocator;
    const P = Presentation(i64);
    var id = try Matrix(i64).identity(a, 4);
    defer id.deinit();
    var second = try id.clone(a);
    defer second.deinit();
    var u = try Matrix(i64).init(a, 4, 1);
    defer u.deinit();
    var v = try Matrix(i64).init(a, 1, 4);
    defer v.deinit();
    u.data[1] = 1;
    v.data[2] = -3;
    second.set(1, 2, 3);
    const p = P{ .memory = .{ .aux = &.{ 2, 2 } }, .input = id, .output = id, .steps = &.{
        .{ .phase = .A, .copy_aux = 0, .blocks = id.data },
        .{ .phase = .B, .copy_aux = 1, .blocks = second.data, .correction = .{ .u = u, .v = v } },
    } };
    try t.expectError(error.PathBudgetExceeded, audit(i64, a, p, 1, 63));
    const report = try audit(i64, a, p, 1, 64);
    try t.expect(report.target_matches);
    try t.expectEqual(64, report.entries);
    second.set(1, 2, 2);
    try t.expect(!(try audit(i64, a, p, 1, 64)).target_matches);
}

test "history expansion with masks, slot mixing, signed sums and rectangular endpoints" {
    const a = std.testing.allocator;
    const m = Memory{ .aux = &.{2}, .c = 2, .slots = 2, .e = &.{2}, .f = &.{2}, .mu = &.{ 0, 1, 1, 0 }, .nu = &.{ 1, 1, 0, 1 } };
    var input = try Matrix(i64).init(a, 32, 3);
    defer input.deinit();
    var output = try Matrix(i64).init(a, 2, 32);
    defer output.deinit();
    var blocks: [96]i64 = undefined;
    for ([_][]i64{ input.data, output.data, &blocks }) |buf| for (buf, 0..) |*v, i| {
        v.* = @as(i64, @intCast(i % 7)) - 3;
    };
    const p = Presentation(i64){ .memory = m, .input = input, .output = output, .steps = &.{
        .{ .phase = .A, .copy_aux = 0, .blocks = blocks[0..32] }, .{ .phase = .B, .copy_aux = 0, .blocks = blocks[32..] },
    } };
    const result = try audit(i64, a, p, 1, 32768);
    try std.testing.expectEqual(24, result.entries);
    try std.testing.expect(!result.target_matches);
}

const routes = @import("routes.zig");
const Split = @import("degeneration.zig").Split;
pub const Geometry = struct {
    s: f64,
    delta: f64,
    positions: []const f64,
    /// Bits carried by the detour. Counts must fit the actual memory.
    detour: routes.Bits,
    c: f64,
    m: f64,
};
pub const Inspection = struct {
    algebra: Audit,
    lengths: routes.Result,
    endpoint_ok: bool,
    memory_ok: bool,
    outputs_ok: bool,
    rank_ok: bool,
    gap_after_corrections: f64,
};

/// Evaluate the finite inequalities in (17.3)–(17.6) with supplied c and
/// M. Account for the rank of each actual UV before projection. The
/// asymptotic hypotheses on prime factors, J and norm growth are external.
/// Slab overhead here covers the supplied corrections only.
pub fn inspect(comptime K: type, a: Allocator, p: Presentation(K), h: usize, max_paths: usize, g: Geometry) !Inspection {
    if (g.positions.len != p.steps.len or !(g.c > 0 and g.c < 1) or !(g.m >= 1 and math.isFinite(g.m))) return error.InvalidParameter;
    const info = try audit(K, a, p, h, max_paths);
    if (p.input.cols != p.output.rows or h == 0) return error.InvalidShape;
    const m = p.memory;
    const bits = routes.Bits{ .c = logSize(m.c), .d = logSize(m.d), .e = groupBits(m.e), .f = groupBits(m.f), .aux = logSize(m.slots * try layout.size(m.aux)) };
    const n = bits.total();
    const outputs = try a.alloc(routes.Output, p.steps.len);
    defer a.free(outputs);
    var endpoint = h;
    for (p.steps, outputs, g.positions) |step, *o, x| {
        const k = m.aux[step.copy_aux];
        endpoint = try times(endpoint, k);
        o.* = .{ .phase = step.phase, .x = x, .bits = logSize(k) };
    }
    if (endpoint != p.input.cols or endpoint > p.input.rows) return error.InvalidShape;
    const deficit = math.log1p(@as(f64, @floatFromInt(p.input.rows - endpoint)) / @as(f64, @floatFromInt(endpoint))) / math.ln2;
    const plan = routes.Plan{ .s = g.s, .delta = g.delta, .bits = bits, .detour = g.detour, .outputs = outputs, .endpoint_deficit = deficit, .only_b = info.certificate.b_a == 0 and bits.e == 0 and bits.f == 0 and g.detour.d == 0 };
    const lengths = try plan.evaluate();
    var rank_ok = true;
    var gap = lengths.gap;
    for (p.steps) |step| if (step.correction) |uv| {
        var mat = try uv.u.mul(a, uv.v);
        defer mat.deinit();
        const r = try mat.rank(a);
        if (r == 0) continue;
        if (logSize(r) - n > -3000 * @log2(g.s)) rank_ok = false;
        gap -= try routes.slabOverhead(n, g.s, logSize(r));
    };
    return .{ .algebra = info, .lengths = lengths, .endpoint_ok = deficit <= math.pow(f64, g.s, -60), .memory_ok = bits.aux <= n / (g.s * g.s) and bits.d >= n / g.s and bits.f <= g.m * bits.d, .outputs_ok = lengths.b_a >= bits.e + bits.f - g.c * bits.d and lengths.b_a + lengths.b_b >= n - g.c * bits.d, .rank_ok = rank_ok, .gap_after_corrections = gap };
}

/// Check every scalar column used on an encoded follower during phase A,
/// the reset and the phase B reads. Counts are per scalar, before taking
/// products of coordinates. Exceptional columns use the repair of §17.3.
pub const Columns = struct { regular: usize = 0, repaired: usize = 0, reset_repairs: usize = 0 };
pub fn checkFollower(split: Split, mask: usize, phase_a: usize, phase_b: usize) !Columns {
    try split.validate();
    if (mask >= split.order()) return error.InvalidMask;
    const first = std.math.cast(i32, phase_a) orelse return error.Overflow;
    const last = std.math.cast(i32, phase_b) orelse return error.Overflow;
    _ = try std.math.mul(usize, std.math.cast(usize, split.order()) orelse return error.Overflow, try std.math.add(usize, phase_a, phase_b));
    var report = Columns{};
    for (0..split.order()) |x| {
        const reset = try split.reset(x, mask);
        if (reset.ambiguous) report.reset_repairs += 1 else if (reset.out != x or reset.exponent != 0) return error.BadReset;
        var l = -first;
        while (l < last) : (l += 1) {
            const trans = if (l < 0) mask else 0;
            const state = try split.encode(x, trans, l);
            if (try split.decode(state.z, state.high, state.chord, trans, l) != x) return error.BadEncoding;
            if (try split.exceptional(x, trans, l)) {
                report.repaired += 1;
                continue;
            }
            var survivors: usize = 0;
            for (0..split.v) |j| if (try split.read(x, trans, l, @intCast(j))) |tr| {
                if (tr.exponent < 0) return error.BadExponent;
                if (tr.exponent == 0) {
                    if (tr.out != x or tr.proposed != (@as(u128, x) + trans) % split.order()) return error.BadRead;
                    survivors += 1;
                }
            };
            if (survivors != 1) return error.BadRead;
            report.regular += 1;
        }
    }
    return report;
}
test "circuit geometry is checked separately from exact correctness" {
    const a = std.testing.allocator;
    var id = try Matrix(i64).identity(a, 4);
    defer id.deinit();
    const p = Presentation(i64){ .memory = .{ .aux = &.{ 2, 2 } }, .input = id, .output = id, .steps = &.{ .{ .phase = .A, .copy_aux = 0, .blocks = id.data }, .{ .phase = .B, .copy_aux = 1, .blocks = id.data } } };
    const g = Geometry{ .s = 3, .delta = 0.05, .positions = &.{ 1.0 / 3.0 + 0.01, 2.0 / 3.0 + 0.01 }, .detour = .{ .c = 0, .d = 0, .e = 0, .f = 0, .aux = 2 }, .c = 0.1, .m = 1 };
    const res = try inspect(i64, a, p, 1, 64, g);
    try std.testing.expect(res.algebra.target_matches and res.endpoint_ok and res.outputs_ok and res.rank_ok);
    try std.testing.expect(!res.memory_ok);
    const v = try checkFollower(.{ .u = 251, .v = 4, .h = 2 }, 417, 2, 2);
    try std.testing.expectEqual(4016, v.regular + v.repaired);
    try std.testing.expect(v.regular > 0 and v.repaired > 0 and v.reset_repairs > 0);
}

/// Validate the scalar choices against all *actual* packed translations
/// of both follower groups. null means the entire digit takes the detour.
/// Counts are by scalar and mask entry, not ranks of unions of columns.
pub const Encoding = struct {
    e: []const ?Split,
    f: []const ?Split,
    pub const Result = struct { columns: Columns, e_bits: f64, f_bits: f64 };
    fn group(dims: []const usize, splits: []const ?Split, masks: []const usize, na: usize, nb: usize, counts: *Columns) !f64 {
        if (splits.len != dims.len) return error.InvalidShape;
        var bits: f64 = 0;
        var stride: usize = 1;
        var i = dims.len;
        while (i != 0) {
            i -= 1;
            if (splits[i]) |s| {
                if (s.order() != dims[i]) return error.InvalidSplit;
                bits += try s.detourBits();
                const zero = [_]usize{0};
                for (if (masks.len == 0) @as([]const usize, &zero) else masks) |packed_mask| {
                    const c = try checkFollower(s, (packed_mask / stride) % dims[i], na, nb);
                    inline for (std.meta.fields(Columns)) |field| {
                        const dst = &@field(counts.*, field.name);
                        dst.* = try std.math.add(usize, dst.*, @field(c, field.name));
                    }
                }
            } else bits += logSize(dims[i]);
            stride = try times(stride, dims[i]);
        }
        return bits;
    }
    pub fn check(enc: Encoding, m: Memory, na: usize, nb: usize) !Result {
        _ = try m.shape(.A);
        var counts = Columns{};
        const e = try group(m.e, enc.e, m.mu, na, nb, &counts);
        const f = try group(m.f, enc.f, m.nu, na, 0, &counts);
        return .{ .columns = counts, .e_bits = e, .f_bits = f };
    }
};

/// Use the prescribed controller detours and derive follower costs from
/// the checked encodings. The auxiliary factor always visits the outputs.
pub fn inspectEncoded(comptime K: type, a: Allocator, p: Presentation(K), h: usize, max_paths: usize, g: Geometry, encoding: Encoding) !struct { inspection: Inspection, encoding: Encoding.Result } {
    _ = try p.size();
    var na: usize = 0;
    for (p.steps) |step| if (step.phase == .A) {
        na += 1;
    };
    const enc = try encoding.check(p.memory, na, p.steps.len - na);
    var measured = g;
    measured.detour.e = enc.e_bits;
    measured.detour.f = enc.f_bits;
    measured.detour.aux = logSize(p.memory.slots * try layout.size(p.memory.aux));
    return .{ .inspection = try inspect(K, a, p, h, max_paths, measured), .encoding = enc };
}
test "encoded inspection binds masks to actual dimensions and phase counts" {
    const t = std.testing;
    const a = t.allocator;
    const m = Memory{ .e = &.{2}, .f = &.{2}, .mu = &.{1}, .nu = &.{1}, .aux = &.{ 2, 2 } };
    const enc = Encoding{ .e = &.{.{ .u = 2, .v = 1, .h = 1 }}, .f = &.{.{ .u = 2, .v = 1, .h = 1 }} };
    var id = try Matrix(i64).identity(a, 16);
    defer id.deinit();
    var blocks: [64]i64 = @splat(0);
    for (0..4) |i| for (0..4) |j| {
        blocks[i * 16 + j * 5] = 1;
    };
    const p = Presentation(i64){ .memory = m, .input = id, .output = id, .steps = &.{ .{ .phase = .A, .copy_aux = 0, .blocks = &blocks }, .{ .phase = .B, .copy_aux = 1, .blocks = blocks[0..32] } } };
    const g = Geometry{ .s = 3, .delta = 0.05, .positions = &.{ 1.0 / 3.0 + 0.01, 2.0 / 3.0 + 0.01 }, .detour = .{ .c = 0, .d = 0, .e = 0, .f = 0, .aux = 0 }, .c = 0.1, .m = 1 };
    const res = try inspectEncoded(i64, a, p, 4, 4096, g, enc);
    try t.expect(res.inspection.algebra.target_matches);
    try t.expectEqual(6, res.encoding.columns.repaired);
    try t.expectEqual(1, res.encoding.e_bits);
    try t.expectEqual(1, res.encoding.f_bits);
    const wrong = Encoding{ .e = &.{.{ .u = 3, .v = 1, .h = 1 }}, .f = enc.f };
    try t.expectError(error.InvalidSplit, wrong.check(m, 1, 1));
}

pub const Schedule = struct {
    s: f64,
    delta: f64,
    positions: []const f64,
    c: f64,
    m: f64,
    splits: routed.Splits,
    routing: routed.Limits = .{},
    expansion: polynomial.Limits = .{},
};
pub const Complete = struct {
    finite: Inspection,
    expansion: polynomial.Counts,
    routing: routed.Values,
    detour: routes.Bits,
    stages: usize,
    /// Check the original read corrections uniformly in the variables.
    uniform_rank_ok: bool,
    /// Check the combined rank after controller and follower repairs.
    combined_rank_ok: bool,
    overhead: f64,
    gap: f64,

    /// Finite numeric checks only. Correctness of the proposed circuit
    /// against X is reported separately by finite.algebra.target_matches.
    pub fn satisfies(self: Complete) bool {
        const f = self.finite;
        return f.endpoint_ok and f.memory_ok and f.outputs_ok and f.rank_ok and self.uniform_rank_ok and self.combined_rank_ok and self.gap >= f.lengths.required_gap;
    }
};

/// Cross-check every entry four ways. The geometry uses the *actual*
/// detours and charges every slab, including resets. A proper polynomial
/// family needs the uniform bound on U,V widths even if the given U*V
/// has smaller rank. For exact comparisons use an exact field.
pub fn inspectComplete(comptime K: type, a: Allocator, p: Presentation(K), h: usize, schedule: Schedule) !Complete {
    const R = alg.Ops(K);
    _ = try p.size();
    if (p.steps.len != schedule.positions.len or p.input.cols != p.output.rows or h == 0) return error.InvalidShape;
    var program = try routed.Program.build(a, p, schedule.splits, schedule.routing);
    defer program.deinit();
    const routing = try program.verify(a, p, schedule.splits, schedule.routing);
    const z = try polynomial.assignment(K, a, p);
    defer a.free(z);
    var poly = try polynomial.evaluateCounted(K, a, p, z, schedule.expansion);
    defer poly.tensor.deinit();
    var decoded = try program.tensor(K, a, p, R.zero, R.zero, schedule.expansion.entries);
    defer decoded.deinit();
    if (!decoded.eql(poly.tensor)) return error.LimitMismatch;
    var reference = try p.evaluate(a);
    defer reference.deinit();
    if (!reference.eql(poly.tensor)) return error.PolynomialMismatch;
    const g = Geometry{ .s = schedule.s, .delta = schedule.delta, .positions = schedule.positions, .detour = program.detour, .c = schedule.c, .m = schedule.m };
    const result = try inspect(K, a, p, h, schedule.expansion.histories, g);
    const overhead = try program.overhead(g.s);
    const peak = result.algebra.certificate.max_relative_rank;
    const cap = routing.peak_rank_cap;
    return .{
        .finite = result,
        .expansion = poly.counts,
        .routing = routing,
        .detour = program.detour,
        .stages = program.stages.len,
        .uniform_rank_ok = peak == 0 or @log2(peak) <= -3000 * @log2(g.s),
        .combined_rank_ok = cap == 0 or logSize(cap) - logSize(program.dim) <= -2000 * @log2(g.s),
        .overhead = overhead,
        .gap = result.lengths.gap - overhead,
    };
}

test "all endpoints, masks, polynomial variables, routed limits and slab costs" {
    const a = std.testing.allocator;
    const t = std.testing;
    const small = Split{ .u = 1, .v = 2, .h = 1 };
    const m = Memory{ .e = &.{2}, .f = &.{2}, .mu = &.{1}, .nu = &.{1}, .aux = &.{ 2, 2 } };
    var id = try Matrix(i64).identity(a, 16);
    defer id.deinit();
    var blocks: [64]i64 = @splat(0);
    for (0..4) |i| for (0..4) |j| {
        blocks[i * 16 + j * 5] = 1;
    };
    var u = try Matrix(i64).init(a, 16, 1);
    defer u.deinit();
    var v = try Matrix(i64).init(a, 1, 16);
    defer v.deinit();
    const p = Presentation(i64){ .memory = m, .input = id, .output = id, .steps = &.{
        .{ .phase = .A, .copy_aux = 0, .blocks = &blocks, .correction = .{ .u = u, .v = v } },
        .{ .phase = .B, .copy_aux = 1, .blocks = blocks[0..32] },
    } };
    var schedule = Schedule{ .s = 3, .delta = 0.05, .positions = &.{ 1.0 / 3.0 + 0.01, 2.0 / 3.0 + 0.01 }, .splits = .{ .e = &.{small}, .f = &.{small} }, .c = 0.1, .m = 1 };
    const result = try inspectComplete(i64, a, p, 4, schedule);
    try t.expectEqual(4, result.stages);
    try t.expectEqual(result.expansion.histories, result.finite.algebra.paths);
    try t.expect(result.finite.algebra.target_matches);
    try t.expect(result.finite.rank_ok and !result.uniform_rank_ok);
    try t.expect(!result.satisfies() and !result.combined_rank_ok);
    try t.expect(result.routing.repaired_f > 0 and result.overhead > 0);
    try t.expect(result.gap < result.finite.gap_after_corrections);
    schedule.expansion.histories = 4095;
    try t.expectError(error.HistoryLimit, inspectComplete(i64, a, p, 4, schedule));
    var broken = p;
    broken.memory.nu = &.{2};
    try t.expectError(error.InvalidMask, inspectComplete(i64, a, broken, 4, schedule));
    broken = p;
    broken.input.data = id.data[1..];
    try t.expectError(error.InvalidShape, inspectComplete(i64, a, broken, 4, schedule));
}

test "the sole phase B needs no resets and sends D directly" {
    const t = std.testing;
    const a = t.allocator;
    var id = try Matrix(i64).identity(a, 4);
    defer id.deinit();
    const p = Presentation(i64){ .memory = .{ .d = 2, .aux = &.{2} }, .input = id, .output = id, .steps = &.{
        .{ .phase = .B, .copy_aux = 0, .blocks = &.{ 1, 0, 0, 1 } },
    } };
    const result = try inspectComplete(i64, a, p, 2, .{ .s = 2, .delta = 0, .positions = &.{0.68}, .splits = .{ .only_b = true }, .c = 0.1, .m = 1 });
    try t.expectEqual(0, result.overhead);
    try t.expectEqual(0, result.detour.d);
    try t.expectEqual(1, result.stages);
    try t.expect(result.finite.algebra.target_matches and result.uniform_rank_ok and result.combined_rank_ok);
}
