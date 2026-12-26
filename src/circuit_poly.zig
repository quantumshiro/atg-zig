//! Polynomial family of Sections 16.1 and 17.3. Each monomial consists
//! of two endpoint variables and either one tied block variable or two
//! low-rank variables per step. Every occurrence has coefficient +1.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const c = @import("circuit.zig");
const layout = @import("layout.zig");
const Tensor = @import("tensor.zig").Tensor;
const Matrix = @import("matrix.zig").Matrix;
const alg = @import("algebra.zig");

pub const Limits = struct {
    histories: usize = 1_000_000,
    terms: usize = 5_000_000,
    entries: usize = 1_000_000,
};
pub const Counts = struct {
    histories: usize,
    terms: usize = 0,
    variables: usize,
    max_degree: usize = 0,
    max_mass: usize = 0,
};

/// Offset of the first entry of each table. The order is input matrix,
/// output matrix, then blocks, U and V per step in time order.
pub const Location = struct { blocks: usize, u: usize, v: usize };
pub const Variables = struct {
    allocator: Allocator,
    total: usize,
    output: usize,
    stages: []Location,

    pub fn init(a: Allocator, p: anytype) !Variables {
        const size = try p.size();
        const stages = try a.alloc(Location, p.steps.len);
        errdefer a.free(stages);
        var n = p.input.data.len + p.output.data.len;
        for (p.steps, stages) |s, *v| {
            v.blocks = n;
            n += s.blocks.len;
            v.u = n;
            if (s.correction) |uv| n += uv.u.data.len;
            v.v = n;
            if (s.correction) |uv| n += uv.v.data.len;
        }
        if (n != size.variables) return error.InvalidShape;
        return .{ .allocator = a, .total = n, .output = p.input.data.len, .stages = stages };
    }
    pub fn deinit(v: *Variables) void {
        v.allocator.free(v.stages);
        v.* = undefined;
    }
};

/// Read off the chosen parameter vector, with repeated blocks represented once.
pub fn assignment(comptime K: type, a: Allocator, p: c.Presentation(K)) ![]K {
    var loc = try Variables.init(a, p);
    defer loc.deinit();
    const z = try a.alloc(K, loc.total);
    errdefer a.free(z);
    @memcpy(z[0..loc.output], p.input.data);
    @memcpy(z[loc.output..][0..p.output.data.len], p.output.data);
    for (p.steps, loc.stages) |s, v| {
        @memcpy(z[v.blocks..v.u], s.blocks);
        if (s.correction) |uv| {
            @memcpy(z[v.u..v.v], uv.u.data);
            @memcpy(z[v.v..][0..uv.v.data.len], uv.v.data);
        }
    }
    for (z) |x| _ = try alg.Ops(K).check(x);
    return z;
}

fn shape(a: Allocator, p: anytype, limits: Limits) ![]usize {
    _ = try p.size();
    const dims = try a.alloc(usize, try math.add(usize, p.steps.len, 2));
    errdefer a.free(dims);
    dims[0] = p.input.cols;
    dims[1] = p.output.rows;
    for (p.steps, dims[2..]) |s, *d| d.* = p.memory.aux[s.copy_aux];
    if (try layout.size(dims) > limits.entries) return error.EntryLimit;
    return dims;
}

/// Return null when the read cannot send this memory index to the next.
/// Non-null indices are relative to the step's block table.
pub fn readVariable(m: c.Memory, phase: c.Phase, row: usize, col: usize) !?usize {
    const sh = try m.shape(phase);
    if (row >= sh.total or col >= sh.total) return error.InvalidIndex;
    return readAt(m, phase, sh.width, row, col);
}

fn readAt(m: c.Memory, phase: c.Phase, width: usize, row: usize, col: usize) !?usize {
    if (row / width != col / width) return null;
    const slot = if (phase == .A) (col / width) % m.slots else 0;
    const labels = if (phase == .A) col / width / m.slots else col / width;
    const ne = try layout.size(m.e);
    const nf = try layout.size(m.f);
    const C = labels / nf / ne / m.d;
    const D = labels / nf / ne % m.d;
    const E = labels / nf % ne;
    const F = labels % nf;
    const block = if (phase == .B) C * ne + E else blk: {
        const key = slot * m.c + C;
        const e = try c.translate(m.e, E, if (m.mu.len == 0) 0 else m.mu[key]);
        const f = try c.translate(m.f, F, if (m.nu.len == 0) 0 else m.nu[key * m.d + D]);
        break :blk (slot * ne + e) * nf + f;
    };
    return (block * width + row % width) * width + col % width;
}

const Choice = struct {
    row: usize,
    col: usize,
    block: ?usize,
    rank: usize,
    fn count(x: Choice) usize {
        return x.rank + @as(usize, @intFromBool(x.block != null));
    }
    fn append(x: Choice, dim: usize, v: Location, k: usize, buf: []usize, pos: *usize) void {
        if (k < x.rank) {
            buf[pos.*] = v.u + x.row * x.rank + k;
            buf[pos.* + 1] = v.v + k * dim + x.col;
            pos.* += 2;
        } else {
            buf[pos.*] = v.blocks + x.block.?;
            pos.* += 1;
        }
    }
};

/// Stream the exact integer polynomial for every entry in tensor order.
/// The receiver provides pub fn term(self, entry:usize, vars:[]const usize)!void.
/// The scratch slice of variable indices expires on return. Repetition of
/// a monomial encodes multiplicity, including when variables are tied.
pub fn stream(a: Allocator, p: anytype, limits: Limits, receiver: anytype) !Counts {
    const dims = try shape(a, p, limits);
    defer a.free(dims);
    const words = try layout.size(dims[2..]);
    const dim = p.input.rows;
    const histories = math.powi(usize, dim, p.steps.len + 1) catch return error.HistoryLimit;
    if (histories > limits.histories) return error.HistoryLimit;
    var loc = try Variables.init(a, p);
    defer loc.deinit();
    const masses = try a.alloc(usize, try layout.size(dims));
    defer a.free(masses);
    @memset(masses, 0);
    const buf = try a.alloc(usize, (try p.size()).degree);
    defer a.free(buf);
    const branches = try a.alloc(Choice, p.steps.len);
    defer a.free(branches);
    const aux = try layout.size(p.memory.aux);
    var info = Counts{ .histories = histories, .variables = loc.total };
    for (0..histories) |path| {
        var rest = path / dim;
        const first = path % dim;
        var last = first;
        var word: usize = 0;
        var count: usize = 1;
        for (p.steps, branches, dims[2..]) |s, *b, d| {
            const next = rest % dim;
            rest /= dim;
            const stride = try layout.size(p.memory.aux[s.copy_aux + 1 ..]);
            word = word * d + (next / stride) % d;
            b.* = .{ .row = next, .col = last, .rank = if (s.correction) |uv| uv.u.cols else 0, .block = try readAt(p.memory, s.phase, if (s.phase == .A) aux else aux * p.memory.slots, next, last) };
            count = math.mul(usize, count, b.count()) catch return error.TermLimit;
            if (count == 0) break;
            last = next;
        }
        if (count == 0) continue;
        if (count > (limits.terms - info.terms) / (dims[0] * dims[1])) return error.TermLimit;
        for (0..count) |option| {
            var k = option;
            var n: usize = 1;
            for (branches, loc.stages) |b, v| {
                b.append(dim, v, k % b.count(), buf, &n);
                k /= b.count();
            }
            for (0..dims[0]) |j| for (0..dims[1]) |i| {
                buf[0] = first * dims[0] + j;
                buf[n] = loc.output + i * dim + last;
                const entry = (j * dims[1] + i) * words + word;
                try receiver.term(entry, buf[0 .. n + 1]);
                info.terms += 1;
                masses[entry] += 1;
                info.max_degree = @max(info.max_degree, n + 1);
                info.max_mass = @max(info.max_mass, masses[entry]);
            };
        }
    }
    return info;
}

/// Evaluate an arbitrary assignment, including the one returned by assignment().
/// Values in the supplied presentation are ignored. Its dimensions, masks,
/// positions of the copied factors and ranks determine the whole family.
pub fn evaluate(comptime K: type, a: Allocator, p: c.Presentation(K), z: []const K, limits: Limits) !Tensor(K) {
    return (try evaluateCounted(K, a, p, z, limits)).tensor;
}

pub fn evaluateCounted(comptime K: type, a: Allocator, p: c.Presentation(K), z: []const K, limits: Limits) !struct { tensor: Tensor(K), counts: Counts } {
    const R = alg.Ops(K);
    const Sink = struct {
        data: []K,
        values: []const K,
        pub fn term(self: @This(), entry: usize, vars: []const usize) !void {
            var x = R.one;
            for (vars) |v| x = try R.mul(x, self.values[v]);
            self.data[entry] = try R.add(self.data[entry], x);
        }
    };
    const dims = try shape(a, p, limits);
    defer a.free(dims);
    if (z.len != (try p.size()).variables) return error.InvalidAssignment;
    for (z) |x| _ = try R.check(x);
    var out = try Tensor(K).init(a, dims);
    errdefer out.deinit();
    const counts = try stream(a, p, limits, Sink{ .data = out.data, .values = z });
    return .{ .tensor = out, .counts = counts };
}

test "streamed polynomial certificate covers every entry and arbitrary assignments" {
    const a = std.testing.allocator;
    const t = std.testing;
    var id = try Matrix(i64).identity(a, 4);
    defer id.deinit();
    var u = try Matrix(i64).init(a, 4, 1);
    defer u.deinit();
    var v = try Matrix(i64).init(a, 1, 4);
    defer v.deinit();
    u.set(3, 0, -2);
    v.set(0, 2, 1);
    const p = c.Presentation(i64){ .input = id, .output = id, .memory = .{ .aux = &.{ 2, 2 } }, .steps = &.{
        .{ .phase = .A, .copy_aux = 0, .blocks = id.data, .correction = .{ .u = u, .v = v } },
        .{ .phase = .B, .copy_aux = 1, .blocks = id.data },
    } };
    const z = try assignment(i64, a, p);
    defer a.free(z);
    const Check = struct {
        pub fn term(_: @This(), _: usize, vars: []const usize) !void {
            try t.expect(vars.len == 4 or vars.len == 5);
            try t.expect(vars[0] < 16 and vars[vars.len - 1] >= 16);
            for (vars) |k| try t.expect(k < 72);
        }
    };
    const stats = try stream(a, p, .{}, Check{});
    try t.expectEqual(72, stats.variables);
    try t.expectEqual(64 * 2 * 16, stats.terms);
    try t.expectEqual(32, stats.max_mass);
    try t.expectEqual(5, stats.max_degree);
    try t.expectError(error.HistoryLimit, stream(a, p, .{ .histories = 63 }, Check{}));
    try t.expectError(error.TermLimit, stream(a, p, .{ .terms = 2047 }, Check{}));
    var actual = try p.evaluate(a);
    defer actual.deinit();
    var reference = try evaluate(i64, a, p, z, .{});
    defer reference.deinit();
    try t.expect(actual.eql(reference));
    @memset(z, 1);
    var ones = try evaluate(i64, a, p, z, .{});
    defer ones.deinit();
    for (ones.data) |x| try t.expectEqual(stats.max_mass, @as(usize, @intCast(x)));
    @memset(z[16..32], 0);
    var zero = try evaluate(i64, a, p, z, .{});
    defer zero.deinit();
    try t.expectEqual(0, zero.supportSize());
    try t.expectError(error.InvalidAssignment, evaluate(i64, a, p, z[0..71], .{}));
}

test "tied variables respect masks, slot mixing and ignored D and F" {
    const t = std.testing;
    const m = c.Memory{ .aux = &.{2}, .c = 2, .d = 2, .e = &.{3}, .f = &.{2}, .slots = 2, .mu = &.{ 0, 1, 2, 2 }, .nu = &.{ 1, 1, 0, 1, 0, 0, 0, 1 } };
    try t.expectEqual(4, (try readVariable(m, .A, 0, 0)).?);
    try t.expectEqual(null, try readVariable(m, .A, 2, 0));
    try t.expectEqual(8, (try readVariable(m, .B, 2, 0)).?);
    try t.expectEqual(8, (try readVariable(m, .B, 30, 28)).?);
    try t.expectEqual(null, try readVariable(m, .B, 4, 0));
    try t.expectError(error.InvalidIndex, readVariable(m, .B, 96, 0));
}
