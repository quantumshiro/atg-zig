//! Section 17.3. A variable-independent routed circuit in the two
//! Laurent parameters. Decoding is performed symbolically, before
//! floating-point evaluation. The controller parameter tends to zero
//! first. The other exponent can be negative on rejected proposals.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const alg = @import("algebra.zig");
const layout = @import("layout.zig");
const circuit = @import("circuit.zig");
const Split = @import("degeneration.zig").Split;
const Matrix = @import("matrix.zig").Matrix;
const Tensor = @import("tensor.zig").Tensor;
const Bits = @import("routes.zig").Bits;

pub const Splits = struct {
    c: ?Split = null,
    d: ?Split = null,
    e: []const ?Split = &.{},
    f: []const ?Split = &.{},
    /// With B only and no followers D travels entirely along the chord.
    only_b: bool = false,

    fn detour(s: ?Split, d: usize) !f64 {
        if (s) |v| {
            try v.validate();
            if (v.order() != d) return error.InvalidSplit;
            return v.detourBits();
        }
        return @log2(@as(f64, @floatFromInt(d)));
    }
    pub fn bits(s: Splits, m: circuit.Memory, phase_a: usize) !Bits {
        _ = try m.shape(.A);
        if (m.e.len != s.e.len or m.f.len != s.f.len) return error.InvalidShape;
        if (s.only_b and (phase_a != 0 or m.e.len != 0 or m.f.len != 0 or s.d != null)) return error.InvalidPhase;
        var b = Bits{ .c = try detour(s.c, m.c), .d = if (s.only_b) 0 else try detour(s.d, m.d), .e = 0, .f = 0, .aux = try detour(null, m.slots * try layout.size(m.aux)) };
        for (s.e, m.e) |v, d| b.e += try detour(v, d);
        for (s.f, m.f) |v, d| b.f += try detour(v, d);
        return b;
    }
};

pub const Limits = struct {
    max_columns: usize = 1_000_000,
    max_proposals: usize = 5_000_000,
    max_edges: usize = 5_000_000,
};

pub const Power = struct {
    controller: i128 = 0,
    follower: i128 = 0,

    pub fn regular(p: Power) bool {
        return p.controller > 0 or (p.controller == 0 and p.follower >= 0);
    }
    pub fn constant(p: Power) bool {
        return p.controller == 0 and p.follower == 0;
    }
    fn pow(comptime K: type, x: K, exponent: i128) !K {
        const R = alg.Ops(K);
        var base = if (exponent < 0) try R.div(R.one, x) else x;
        var q = @abs(exponent);
        var result = R.one;
        while (q != 0) {
            if ((q & 1) != 0) result = try R.mul(result, base);
            q >>= 1;
            if (q != 0) base = try R.mul(base, base);
        }
        return result;
    }
    pub fn evaluate(p: Power, comptime K: type, follower: K, controller: K) !K {
        const R = alg.Ops(K);
        if (!p.regular()) return error.Pole;
        if (p.controller != 0 and R.eql(controller, R.zero)) return R.zero;
        if (p.follower < 0 and R.eql(follower, R.zero)) return error.LimitOrder;
        return R.mul(try pow(K, controller, p.controller), try pow(K, follower, p.follower));
    }
};

pub const Edge = struct {
    row: usize,
    /// Index within this step's tied read variables. null denotes a unit
    /// coefficient in a reset. Low-rank terms stay factored separately.
    block: ?usize,
    exponent: Power,
};

pub const Action = enum { read_a, reset_f, reset_e, read_b };
pub const Stage = struct {
    action: Action,
    read: ?usize,
    follower_count: i32,
    control_count: i32,
    controller_bad: usize = 0,
    follower_bad: usize = 0,
    original_rank_cap: usize = 0,
    rank_cap: usize = 0,

    fn make(n: usize, a: usize, only_b: bool) !Stage {
        if (n < a) return .{ .action = .read_a, .read = n, .follower_count = -@as(i32, @intCast(a - n)), .control_count = 0 };
        const k = n - a;
        if (!only_b and k < 2) return .{ .action = if (k == 0) .reset_f else .reset_e, .read = null, .follower_count = 0, .control_count = @intCast(k) };
        const j = if (only_b) n else n - 2;
        return .{ .action = .read_b, .read = j, .follower_count = @intCast(j - a), .control_count = @intCast(k) };
    }
};

/// A state in the original (decoded) memory basis.
const State = struct { c: usize, d: usize, e: usize, f: usize, slot: usize, aux: usize };
const Context = struct {
    m: circuit.Memory,
    s: Splits,
    ne: usize,
    nf: usize,
    aux: usize,
    dim: usize,

    fn init(m: circuit.Memory, s: Splits, na: usize) !Context {
        _ = try s.bits(m, na);
        return .{ .m = m, .s = s, .ne = try layout.size(m.e), .nf = try layout.size(m.f), .aux = try layout.size(m.aux), .dim = (try m.shape(.A)).total };
    }
    fn index(ctx: Context, x: State) usize {
        return (((((x.c * ctx.m.d + x.d) * ctx.ne + x.e) * ctx.nf + x.f) * ctx.m.slots + x.slot) * ctx.aux + x.aux);
    }
    fn state(ctx: Context, i: usize) State {
        const s = i / ctx.aux;
        const f = s / ctx.m.slots;
        const e = f / ctx.nf;
        const d = e / ctx.ne;
        return .{ .c = d / ctx.m.d, .d = d % ctx.m.d, .e = e % ctx.ne, .f = f % ctx.nf, .slot = s % ctx.m.slots, .aux = i % ctx.aux };
    }
    fn mu(ctx: Context, x: State) usize {
        return if (ctx.m.mu.len == 0) 0 else ctx.m.mu[x.slot * ctx.m.c + x.c];
    }
    fn nu(ctx: Context, x: State) usize {
        return if (ctx.m.nu.len == 0) 0 else ctx.m.nu[(x.slot * ctx.m.c + x.c) * ctx.m.d + x.d];
    }
    fn badF(ctx: Context, st: Stage, x: State) !bool {
        const l = st.follower_count;
        return switch (st.action) {
            .read_a => try badColumns(ctx.m.e, ctx.s.e, x.e, ctx.mu(x), l) or try badColumns(ctx.m.f, ctx.s.f, x.f, ctx.nu(x), l),
            .read_b => badColumns(ctx.m.e, ctx.s.e, x.e, 0, l),
            .reset_f => badColumns(ctx.m.f, ctx.s.f, x.f, ctx.nu(x), null),
            .reset_e => badColumns(ctx.m.e, ctx.s.e, x.e, ctx.mu(x), null),
        };
    }
};

fn badColumns(dims: []const usize, ss: []const ?Split, x: usize, mask: usize, count: ?i32) !bool {
    var stride: usize = 1;
    var i = dims.len;
    while (i != 0) {
        i -= 1;
        if (ss[i]) |s| {
            const u = (x / stride) % dims[i];
            const a = (mask / stride) % dims[i];
            if (count) |l| {
                if (try s.exceptional(u, a, l)) return true;
            } else if ((try s.reset(u, a)).ambiguous) return true;
        }
        stride *= dims[i];
    }
    return false;
}

const Choice = struct {
    out: usize,
    proposed: usize,
    exponent: i128 = 0,
    fn direct(x: usize) Choice {
        return .{ .out = x, .proposed = x };
    }
};

fn control(split: ?Split, x: usize, count: i32, j: usize) !?Choice {
    const s = split orelse return .direct(x);
    const q = try s.read(x, 0, count, @intCast(j)) orelse return null;
    if (q.exponent < 0 or (q.exponent == 0 and (q.out != x or q.proposed != x))) return error.BadController;
    return .{ .out = @intCast(q.out), .proposed = @intCast(q.proposed), .exponent = q.exponent };
}

fn choices(ss: []const ?Split) usize {
    var total: usize = 1;
    for (ss) |s| if (s) |v| {
        total *= v.v;
    };
    return total;
}

/// Enumerate a joint proposal using one mixed-radix ordinal. A scalar
/// without a split uses the entire translated value on the detour.
fn readGroup(dims: []const usize, ss: []const ?Split, x: usize, mask: usize, l: i32, ordinal: usize) !?Choice {
    var q = ordinal;
    var stride: usize = 1;
    var i = dims.len;
    var y = Choice.direct(0);
    while (i != 0) {
        i -= 1;
        const d = dims[i];
        const u = (x / stride) % d;
        const a = (mask / stride) % d;
        if (ss[i]) |s| {
            const prop = try s.read(u, a, l, @intCast(q % s.v)) orelse return null;
            q /= s.v;
            y.exponent = try math.add(i128, y.exponent, prop.exponent);
            y.out += stride * @as(usize, @intCast(prop.out));
            y.proposed += stride * @as(usize, @intCast(prop.proposed));
        } else {
            y.out += stride * u;
            y.proposed += stride * @as(usize, @intCast((@as(u128, u) + a) % d));
        }
        stride *= d;
    }
    return y;
}

const Restored = struct { out: usize = 0, exponent: i128 = 0 };

/// A wrong controller proposal can change how both follower groups
/// decode. Preserve the actual chord digit and high bin throughout.
/// At the F reset, E keeps its encoded digit but sees the output C.
fn reset(dims: []const usize, ss: []const ?Split, x: usize, incoming: usize, guessed: ?usize, outgoing: usize) !Restored {
    var r = Restored{};
    var i = dims.len;
    var stride: usize = 1;
    while (i != 0) {
        i -= 1;
        const d = dims[i];
        const u = (x / stride) % d;
        const a = (incoming / stride) % d;
        const h = if (guessed) |g| (g / stride) % d else 0;
        const b = (outgoing / stride) % d;
        if (ss[i]) |s| {
            const z = try s.encode(u, a, 0);
            var weight: i128 = 0;
            const out = if (guessed != null) blk: {
                const implied = try s.decode(z.z, z.high, z.chord, h, 0);
                const step = try s.reset(implied, h);
                weight = step.weight;
                break :blk step.out;
            } else try s.decode(z.z, z.high, z.chord, b, 0);
            const dst = try s.encode(out, b, 0);
            r.out += stride * @as(usize, @intCast(out));
            r.exponent = try math.add(i128, r.exponent, weight + dst.gamma - z.gamma);
        } else {
            const y = @mod(@as(i128, u) + a - h - b, @as(i128, d));
            r.out += stride * @as(usize, @intCast(y));
        }
        stride *= d;
    }
    return r;
}

/// A circuit letter has one physical transition per allowed proposal,
/// followed by a free output projection. The list of generic UV terms
/// is evaluated separately to retain the supplied rank factorization.
const Builder = struct {
    a: Allocator,
    limits: Limits,
    ctx: Context,
    edges: std.ArrayList(Edge) = .empty,
    proposals: usize = 0,

    fn charge(b: *Builder) !void {
        if (b.proposals >= b.limits.max_proposals) return error.ProposalLimit;
        b.proposals += 1;
    }
    fn emit(b: *Builder, edge: Edge) !void {
        if (b.edges.items.len >= b.limits.max_edges) return error.EdgeLimit;
        if (!edge.exponent.regular()) return error.Pole;
        try b.edges.append(b.a, edge);
    }

    fn block(b: *Builder, width: usize, id: usize, col: usize, row: usize, exp: Power) !void {
        for (0..width) |i| {
            try b.emit(.{ .row = row + i, .block = (id * width + i) * width + col, .exponent = exp });
        }
    }
    fn repair(b: *Builder, st: Stage, x: State) !void {
        const m = b.ctx;
        const ix = m.index(x);
        if (st.read == null) return b.emit(.{ .row = ix, .block = null, .exponent = .{} });
        const width = if (st.action == .read_a) m.aux else m.m.slots * m.aux;
        const id = if (st.action == .read_a)
            (x.slot * m.ne + try circuit.translate(m.m.e, x.e, m.mu(x))) * m.nf + try circuit.translate(m.m.f, x.f, m.nu(x))
        else
            x.c * m.ne + x.e;
        try b.block(width, id, ix % width, ix - ix % width, .{});
    }
    fn read(b: *Builder, st: Stage, x: State, c: Choice) !void {
        const m = b.ctx;
        const phase_a = st.action == .read_a;
        const width = if (phase_a) m.aux else m.aux * m.m.slots;
        const mu = if (phase_a) m.mu(x) else 0;
        const nc = if (phase_a) choices(m.s.f) else 1;
        for (0..choices(m.s.e)) |a| {
            try b.charge();
            const e = try readGroup(m.m.e, m.s.e, x.e, mu, st.follower_count, a) orelse continue;
            for (0..nc) |j| {
                try b.charge();
                const f = if (phase_a) try readGroup(m.m.f, m.s.f, x.f, m.nu(x), st.follower_count, j) orelse continue else Choice.direct(x.f);
                var y = x;
                y.c = c.out;
                y.e = e.out;
                y.f = f.out;
                const id = if (phase_a) (x.slot * m.ne + e.proposed) * m.nf + f.proposed else c.proposed * m.ne + e.proposed;
                const col = m.index(x) % width;
                try b.block(width, id, col, m.index(y) - col, .{ .controller = c.exponent, .follower = try math.add(i128, e.exponent, f.exponent) });
            }
        }
    }
    fn resets(b: *Builder, st: Stage, x: State, c: Choice, d: Choice) !void {
        const m = b.ctx;
        var proposed = x;
        proposed.c = c.proposed;
        proposed.d = d.proposed;
        var y = x;
        y.c = c.out;
        y.d = d.out;
        const first = st.action == .reset_f;
        const e = try reset(m.m.e, m.s.e, x.e, m.mu(x), if (first) null else m.mu(proposed), if (first) m.mu(y) else 0);
        const f = if (first) try reset(m.m.f, m.s.f, x.f, m.nu(x), m.nu(proposed), 0) else Restored{ .out = x.f };
        y.e = e.out;
        y.f = f.out;
        try b.emit(.{ .row = m.index(y), .block = null, .exponent = .{ .controller = c.exponent + d.exponent, .follower = try math.add(i128, e.exponent, f.exponent) } });
    }
    fn column(b: *Builder, st: *Stage, ix: usize) !void {
        const m = b.ctx;
        const x = m.state(ix);
        const fs = try m.badF(st.*, x);
        if (fs) st.follower_bad += 1;
        const cs = if (st.action == .read_a) null else m.s.c;
        const ds = if (st.action == .reset_f) m.s.d else null;
        const bad_c = if (cs) |v| try v.exceptional(x.c, 0, st.control_count) else false;
        const bad_d = if (ds) |v| try v.exceptional(x.d, 0, 0) else false;
        const bad = bad_c or bad_d;
        if (bad) st.controller_bad += 1;
        const sc = if (bad) null else cs;
        const sd = if (bad) null else ds;
        const nc: usize = if (sc) |v| v.v else 1;
        const nd: usize = if (sd) |v| v.v else 1;
        for (0..nc) |i| {
            try b.charge();
            const c = try control(sc, x.c, st.control_count, i) orelse continue;
            for (0..nd) |j| {
                try b.charge();
                const d = try control(sd, x.d, 0, j) orelse continue;
                // The first repair cancels only the zero-controller part.
                // Every other proposal is retained even on a bad column.
                if (c.exponent + d.exponent == 0 and fs) {
                    try b.repair(st.*, x);
                } else if (st.read != null) {
                    try b.read(st.*, x, c);
                } else {
                    try b.resets(st.*, x, c, d);
                }
            }
        }
    }
};

fn phaseCount(p: anytype) usize {
    for (p.steps, 0..) |step, i| if (step.phase == .B) return i;
    return p.steps.len;
}

pub const Values = struct { terms: usize = 0, surviving: usize = 0, repaired_f: usize = 0, repaired_c: usize = 0, peak_rank_cap: usize = 0, has_follower_pole: bool = false };

pub const Program = struct {
    allocator: Allocator,
    dim: usize,
    stages: []Stage,
    offsets: []usize,
    edges: []Edge,
    proposals: usize,
    detour: Bits,

    pub fn deinit(p: *Program) void {
        p.allocator.free(p.stages);
        p.allocator.free(p.offsets);
        p.allocator.free(p.edges);
        p.* = undefined;
    }
    pub fn build(a: Allocator, p: anytype, s: Splits, limits: Limits) !Program {
        _ = try p.size();
        const na = phaseCount(p);
        const ctx = try Context.init(p.memory, s, na);
        const count = try math.add(usize, p.steps.len, if (s.only_b) 0 else 2);
        if (count > math.maxInt(i32)) return error.Overflow;
        const cols = try math.mul(usize, count, ctx.dim);
        if (cols > limits.max_columns) return error.ColumnLimit;
        const stages = try a.alloc(Stage, count);
        errdefer a.free(stages);
        const offsets = try a.alloc(usize, try math.add(usize, cols, 1));
        errdefer a.free(offsets);
        var b = Builder{ .a = a, .limits = limits, .ctx = ctx };
        defer b.edges.deinit(a);
        for (stages, 0..) |*st, k| {
            st.* = try Stage.make(k, na, s.only_b);
            if (st.read) |r| {
                if (p.steps[r].correction) |f| st.original_rank_cap = f.u.cols;
            }
            for (0..ctx.dim) |j| {
                offsets[k * ctx.dim + j] = b.edges.items.len;
                try b.column(st, j);
            }
            st.rank_cap = @min(ctx.dim, st.original_rank_cap +| st.follower_bad +| st.controller_bad);
        }
        offsets[cols] = b.edges.items.len;
        const detour = try s.bits(p.memory, na);
        return .{ .allocator = a, .dim = ctx.dim, .stages = stages, .offsets = offsets, .edges = try b.edges.toOwnedSlice(a), .proposals = b.proposals, .detour = detour };
    }

    pub fn column(q: Program, k: usize, j: usize) ![]const Edge {
        if (k >= q.stages.len or j >= q.dim) return error.InvalidIndex;
        const i = try math.add(usize, try math.mul(usize, k, q.dim), j);
        if (q.offsets.len < 2 or i >= q.offsets.len - 1 or q.offsets[i] > q.offsets[i + 1] or q.offsets[i + 1] > q.edges.len) return error.InvalidOffsets;
        return q.edges[q.offsets[i]..q.offsets[i + 1]];
    }

    /// Independently verify the surviving variable of each expression
    /// against the original presentation for every input and output.
    /// No numeric assignment and no matrix powers are used here.
    pub fn checkLimit(q: Program, a: Allocator, p: anytype) !Values {
        _ = try p.size();
        if (q.dim != p.input.rows) return error.InvalidShape;
        const cols = try math.mul(usize, q.stages.len, q.dim);
        if (q.offsets.len != try math.add(usize, cols, 1) or q.offsets[0] != 0 or q.offsets[cols] != q.edges.len) return error.InvalidOffsets;
        const m = p.memory;
        const ne = try layout.size(m.e);
        const nf = try layout.size(m.f);
        const aux = try layout.size(m.aux);
        const na = phaseCount(p);
        const only_b = q.stages.len == p.steps.len;
        if ((only_b and (na != 0 or m.e.len != 0 or m.f.len != 0)) or
            (!only_b and q.stages.len != try math.add(usize, p.steps.len, 2)) or
            q.stages.len > math.maxInt(i32)) return error.InvalidPhase;
        const seen = try a.alloc(bool, aux * m.slots);
        defer a.free(seen);
        var info = Values{ .terms = q.edges.len };
        for (q.stages, 0..) |st, k| {
            const expected = try Stage.make(k, na, only_b);
            if (st.action != expected.action or st.read != expected.read or st.follower_count != expected.follower_count or st.control_count != expected.control_count) return error.InvalidStage;
            var rank: usize = 0;
            if (st.read) |r| {
                if (p.steps[r].correction) |f| rank = f.u.cols;
            }
            if (rank != st.original_rank_cap or st.follower_bad > q.dim or st.controller_bad > q.dim or
                st.rank_cap != @min(q.dim, rank +| st.follower_bad +| st.controller_bad)) return error.InvalidRank;
            info.repaired_f += st.follower_bad;
            info.repaired_c += st.controller_bad;
            info.peak_rank_cap = @max(info.peak_rank_cap, st.rank_cap);
            const width = switch (st.action) {
                .read_a => aux,
                .read_b => m.slots * aux,
                else => 1,
            };
            for (0..q.dim) |j| {
                const base = j - j % width;
                const slot = (j / aux) % m.slots;
                const f = (j / aux / m.slots) % nf;
                const e = (j / aux / m.slots / nf) % ne;
                const d = (j / aux / m.slots / nf / ne) % m.d;
                const c = j / aux / m.slots / nf / ne / m.d;
                const key = slot * m.c + c;
                const id = if (st.action == .read_a) blk: {
                    const v = try circuit.translate(m.e, e, if (m.mu.len == 0) 0 else m.mu[key]);
                    const w = try circuit.translate(m.f, f, if (m.nu.len == 0) 0 else m.nu[key * m.d + d]);
                    break :blk (slot * ne + v) * nf + w;
                } else c * ne + e;
                @memset(seen[0..width], false);
                for (try q.column(k, j)) |v| {
                    if (v.row >= q.dim or !v.exponent.regular()) return error.InvalidTerm;
                    if (st.read) |r| {
                        if ((v.block orelse return error.InvalidTerm) >= p.steps[r].blocks.len) return error.InvalidTerm;
                    } else if (v.block != null) return error.InvalidTerm;
                    if (v.exponent.follower < 0) info.has_follower_pole = true;
                    if (!v.exponent.constant()) continue;
                    info.surviving += 1;
                    if (v.row < base or v.row >= base + width or seen[v.row - base]) return error.InvalidSurvivor;
                    seen[v.row - base] = true;
                    if (st.read != null and v.block.? != (id * width + v.row - base) * width + j % width) return error.InvalidVariable;
                }
                if (std.mem.indexOfScalar(bool, seen[0..width], false) != null) return error.MissingSurvivor;
            }
        }
        return info;
    }

    /// Also rederive every discarded term, the rank accounting and the
    /// cost of all routed digits, independently of the parameter values.
    pub fn verify(q: Program, a: Allocator, p: anytype, s: Splits, limits: Limits) !Values {
        const info = try q.checkLimit(a, p);
        var rebuilt = try Program.build(a, p, s, limits);
        defer rebuilt.deinit();
        if (q.proposals != rebuilt.proposals or !std.meta.eql(q.detour, rebuilt.detour) or
            !std.mem.eql(usize, q.offsets, rebuilt.offsets) or q.edges.len != rebuilt.edges.len) return error.InvalidProgram;
        for (q.stages, rebuilt.stages) |x, y| if (!std.meta.eql(x, y)) return error.InvalidStage;
        for (q.edges, rebuilt.edges) |x, y| if (!std.meta.eql(x, y)) return error.InvalidTerm;
        return info;
    }

    fn apply(q: Program, comptime K: type, a: Allocator, p: circuit.Presentation(K), k: usize, input: Matrix(K), letter: ?usize, follower_z: K, controller_z: K) !Matrix(K) {
        const R = alg.Ops(K);
        const st = q.stages[k];
        var output = try Matrix(K).init(a, q.dim, input.cols);
        errdefer output.deinit();
        for (0..q.dim) |j| {
            for (try q.column(k, j)) |v| {
                const coeff = try v.exponent.evaluate(K, follower_z, controller_z);
                if (R.eql(coeff, R.zero)) continue;
                const x = if (v.block) |ix| p.steps[st.read.?].blocks[ix] else R.one;
                const w = try R.mul(x, coeff);
                if (R.eql(w, R.zero)) continue;
                for (output.row(v.row), input.row(j)) |*u, y| u.* = try R.add(u.*, try R.mul(w, y));
            }
        }
        if (st.read) |r| {
            const step = p.steps[r];
            if (step.correction) |uv| {
                var mid = try uv.v.mul(a, input);
                defer mid.deinit();
                var extra = try uv.u.mul(a, mid);
                defer extra.deinit();
                for (output.data, extra.data) |*u, y| u.* = try R.add(u.*, y);
            }
            const stride = try layout.size(p.memory.aux[step.copy_aux + 1 ..]);
            const width = p.memory.aux[step.copy_aux];
            const symbol = letter orelse return error.InvalidProjection;
            if (symbol >= width) return error.InvalidIndex;
            for (0..q.dim) |i| if (i / stride % width != symbol) {
                @memset(output.row(i), R.zero);
            };
        }
        return output;
    }

    fn run(q: Program, comptime K: type, a: Allocator, p: circuit.Presentation(K), word: []const usize, follower_z: K, controller_z: K) !Matrix(K) {
        if (word.len != p.steps.len) return error.InvalidShape;
        var v = try p.input.clone(a);
        defer v.deinit();
        for (q.stages, 0..) |st, k| {
            const next = try q.apply(K, a, p, k, v, if (st.read) |r| word[r] else null, follower_z, controller_z);
            v.deinit();
            v = next;
        }
        return p.output.mul(a, v);
    }

    /// Give both parameters the value zero to take the ordered limit.
    /// Give nonzero values to evaluate the decoded routed family.
    pub fn slice(q: Program, comptime K: type, a: Allocator, p: circuit.Presentation(K), word: []const usize, follower_z: K, controller_z: K) !Matrix(K) {
        _ = try q.checkLimit(a, p);
        return q.run(K, a, p, word, follower_z, controller_z);
    }

    /// Complete tensor, including the two rectangular endpoint maps,
    /// the low-rank factors and every intervening output projection.
    pub fn tensor(q: Program, comptime K: type, a: Allocator, p: circuit.Presentation(K), follower_z: K, controller_z: K, max_entries: usize) !Tensor(K) {
        _ = try q.checkLimit(a, p);
        const dims = try a.alloc(usize, try math.add(usize, p.steps.len, 2));
        defer a.free(dims);
        dims[0] = p.input.cols;
        dims[1] = p.output.rows;
        for (p.steps, dims[2..]) |r, *d| d.* = p.memory.aux[r.copy_aux];
        if (try layout.size(dims) > max_entries) return error.EntryLimit;
        var out = try Tensor(K).init(a, dims);
        errdefer out.deinit();
        const word = try a.alloc(usize, p.steps.len);
        defer a.free(word);
        const count = try layout.size(dims[2..]);
        for (0..count) |i| {
            try layout.decode(dims[2..], i, word);
            var mat = try q.run(K, a, p, word, follower_z, controller_z);
            defer mat.deinit();
            for (0..mat.rows) |r| for (mat.row(r), 0..) |x, c| {
                out.data[(c * mat.rows + r) * count + i] = x;
            };
        }
        return out;
    }

    /// Report the correction cost for the two basis changes, the two
    /// inserted resets and the supplied rank channels at each read.
    pub fn overhead(q: Program, s: f64) !f64 {
        if (q.dim == 0) return error.InvalidShape;
        const n = @log2(@as(f64, @floatFromInt(q.dim)));
        if (n < 1 or !math.isFinite(s) or s <= 1) return error.InvalidParameter;
        var cost: f64 = 0;
        for (q.stages) |st| {
            if (st.rank_cap == 0) continue;
            if (st.rank_cap > q.dim) return error.InvalidRank;
            const h = @log2(@as(f64, @floatFromInt(st.rank_cap)));
            cost += try @import("routes.zig").slabOverhead(n, s, h);
        }
        return alg.Ops(f64).check(cost);
    }
};

test "a routed two-phase product with tied blocks, slot mixing, projections and a correction" {
    const t = std.testing;
    const a = t.allocator;
    const m = circuit.Memory{ .c = 2, .d = 2, .e = &.{2}, .f = &.{2}, .slots = 2, .aux = &.{2}, .mu = &.{ 0, 1, 1, 0 }, .nu = &.{ 0, 1, 1, 0, 1, 1, 0, 1 } };
    var lin = try Matrix(i64).init(a, 64, 3);
    defer lin.deinit();
    var lout = try Matrix(i64).init(a, 2, 64);
    defer lout.deinit();
    var u = try Matrix(i64).init(a, 64, 1);
    defer u.deinit();
    var v = try Matrix(i64).init(a, 1, 64);
    defer v.deinit();
    u.set(19, 0, 3);
    v.set(0, 44, -2);
    var data: [96]i64 = undefined;
    for ([_][]i64{ lin.data, lout.data, &data }) |xs| for (xs, 0..) |*x, j| {
        x.* = @as(i64, @intCast(j % 9)) - 3;
    };
    const p = circuit.Presentation(i64){ .memory = m, .input = lin, .output = lout, .steps = &.{
        .{ .phase = .A, .copy_aux = 0, .blocks = data[0..32], .correction = .{ .u = u, .v = v } },
        .{ .phase = .B, .copy_aux = 0, .blocks = data[32..] },
    } };
    var expected = try p.evaluate(a);
    defer expected.deinit();
    const split = Split{ .u = 1, .v = 2, .h = 1 };
    const enc = Splits{ .c = split, .d = split, .e = &.{split}, .f = &.{split} };
    for ([_]Splits{ enc, .{ .e = &.{null}, .f = &.{null} } }) |s| {
        var q = try Program.build(a, p, s, .{});
        defer q.deinit();
        const report = try q.verify(a, p, s, .{});
        try t.expectEqual(4, q.stages.len);
        try t.expectEqual(Action.reset_f, q.stages[1].action);
        try t.expectEqual(Action.reset_e, q.stages[2].action);
        try t.expectEqual(64 * (2 + 1 + 1 + 4), report.surviving);
        try t.expectEqual(if (s.c != null) @as(usize, 192) else 0, report.repaired_c);
        var out = try q.tensor(i64, a, p, 0, 0, 24);
        defer out.deinit();
        try t.expect(expected.eql(out));
        try t.expect(try q.overhead(2) > 0);
        try t.expectError(error.EntryLimit, q.tensor(i64, a, p, 0, 0, 23));
        var first = &q.edges[0];
        const saved = first.*;
        first.block = 1;
        try t.expectError(error.InvalidVariable, q.checkLimit(a, p));
        first.* = saved;
        first.exponent.controller = 1;
        try t.expectError(error.MissingSurvivor, q.checkLimit(a, p));
    }
    try t.expectError(error.ColumnLimit, Program.build(a, p, enc, .{ .max_columns = 255 }));
    try t.expectError(error.ProposalLimit, Program.build(a, p, enc, .{ .max_proposals = 4 }));
    try t.expectError(error.EdgeLimit, Program.build(a, p, enc, .{ .max_edges = 8 }));
}

test "controller turns at F reset, changing E translation and retaining follower poles" {
    const a = std.testing.allocator;
    const t = std.testing;
    const c = Split{ .u = 57, .v = 2, .h = 1 };
    var mu: [114]usize = undefined;
    var nu: [114]usize = undefined;
    for (0..114) |i| {
        mu[i] = i % 2;
        nu[i] = i % 4;
    }
    const m = circuit.Memory{ .c = 114, .e = &.{2}, .f = &.{4}, .mu = &mu, .nu = &nu, .aux = &.{} };
    var lin = try Matrix(i64).init(a, 912, 1);
    defer lin.deinit();
    var lout = try Matrix(i64).init(a, 1, 912);
    defer lout.deinit();
    @memset(lin.data, 1);
    @memset(lout.data, 1);
    const p = circuit.Presentation(i64){ .memory = m, .input = lin, .output = lout, .steps = &.{} };
    const s = Splits{ .c = c, .e = &.{null}, .f = &.{.{ .u = 2, .v = 2, .h = 1 }} };
    var q = try Program.build(a, p, s, .{});
    defer q.deinit();
    const report = try q.verify(a, p, s, .{});
    try t.expect(report.repaired_c > 0 and report.terms > report.surviving);
    try t.expectEqual(2 * 912, report.surviving);
    try t.expect(report.has_follower_pole);
    try t.expectError(error.LimitOrder, q.slice(i64, a, p, &.{}, 0, 1));
    var out = try q.slice(i64, a, p, &.{}, 0, 0);
    defer out.deinit();
    try t.expectEqual(912, out.get(0, 0));
    var all = try q.slice(i64, a, p, &.{}, 1, 1);
    defer all.deinit();
    try t.expect(all.get(0, 0) > 912);
    // A negative power of the follower parameter must not be evaluated
    // before its positive controller power has been eliminated.
    const exponent = Power{ .controller = 1, .follower = -2 };
    try t.expectEqual(0, try exponent.evaluate(i64, 0, 0));
    try t.expectError(error.LimitOrder, exponent.evaluate(i64, 0, 1));
    try t.expectError(error.Pole, (Power{ .follower = -1 }).evaluate(i64, 1, 1));
}

test "nontrivial follower, controller-only, and zero-step ordered limits" {
    const t = std.testing;
    const a = t.allocator;
    const split = Split{ .u = 101, .v = 2, .h = 1 };
    var lin = try Matrix(i64).init(a, 404, 1);
    defer lin.deinit();
    var lout = try Matrix(i64).init(a, 1, 404);
    defer lout.deinit();
    @memset(lin.data, 1);
    @memset(lout.data, 1);
    const blocks = [_]i64{1} ** (202 * 4);
    for ([_]bool{ false, true }) |only_b| {
        var mask: [202]usize = @splat(0);
        mask[0] = 1;
        const m = if (only_b) circuit.Memory{ .c = 202, .aux = &.{2} } else circuit.Memory{ .e = &.{202}, .mu = mask[0..1], .aux = &.{2} };
        const p = circuit.Presentation(i64){ .memory = m, .input = lin, .output = lout, .steps = &.{.{ .phase = if (only_b) .B else .A, .copy_aux = 0, .blocks = &blocks }} };
        const s = if (only_b) Splits{ .only_b = true, .c = split } else Splits{ .e = &.{split} };
        var q = try Program.build(a, p, s, .{});
        defer q.deinit();
        const info = try q.verify(a, p, s, .{});
        try t.expect(info.terms > info.surviving);
        var out = try q.tensor(i64, a, p, 0, 0, 2);
        defer out.deinit();
        try t.expectEqualSlices(i64, &.{ 404, 404 }, out.data);
        var shifted = try q.slice(i64, a, p, &.{0}, 1, 1);
        defer shifted.deinit();
        try t.expect(shifted.get(0, 0) > 404);
        for (q.edges) |*edge| if (!edge.exponent.constant()) {
            edge.exponent.follower += 1;
            try t.expectError(error.InvalidTerm, q.verify(a, p, s, .{}));
            break;
        };
    }
    const z = circuit.Presentation(i64){ .memory = .{ .c = 404, .aux = &.{} }, .input = lin, .output = lout, .steps = &.{} };
    var q = try Program.build(a, z, .{ .only_b = true }, .{});
    defer q.deinit();
    var out = try q.slice(i64, a, z, &.{}, 0, 0);
    defer out.deinit();
    try t.expectEqual(404, out.get(0, 0));
}
