//! Finite report compiler for §15. One old selector/descriptor pair per
//! live word. The first cell is the initial idle flag. Each binary digit
//! of the match count adds a data cell and the next idle flag.
//! See verify/AtgCheck/PlatformScan.lean and PlatformReports.lean.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const factor = @import("feedback_factor.zig");
const Check = factor.Check;
const Ref = factor.Ref;

pub const Pair = @import("feedback_side.zig").Pair;

pub const Limits = struct {
    /// Includes nonmatching pairs that must be inspected.
    pairs: usize = 1 << 20,
    /// Limits the number of truth table entries read during a digit search.
    observations: usize = 10_000_000,
    worker: factor.Limits = .{},
};

fn bit(n: usize, i: usize) u1 {
    return @truncate(n >> @intCast(i));
}

fn cell(i: usize) Ref {
    return .{ .shared = i };
}

/// The index owns its data. Live pairs are in selector-major order.
/// Use initWithDepth when checking the exact header width of a catalog.
pub const Index = struct {
    allocator: A,
    matches: []const Pair,
    depth: usize,
    selectors: usize,
    descriptors: usize,

    pub fn init(a: A, selectors: []const i64, descriptors: []const i64, exponent: i64, limits: Limits) !Index {
        const pairs = try math.mul(usize, selectors.len, descriptors.len);
        return initWithDepth(a, selectors, descriptors, exponent, @bitSizeOf(usize) - @as(usize, @clz(pairs)), limits);
    }

    pub fn initWithDepth(a: A, selectors: []const i64, descriptors: []const i64, exponent: i64, depth: usize, limits: Limits) !Index {
        const pairs = try math.mul(usize, selectors.len, descriptors.len);
        if (pairs > limits.pairs) return error.PairLimit;
        if (depth > @bitSizeOf(usize) or depth < @bitSizeOf(usize) - @as(usize, @clz(pairs))) return error.InvalidDepth;
        var live: std.ArrayList(Pair) = .empty;
        defer live.deinit(a);
        // Add in a wider type. An out-of-range sum cannot equal exponent.
        if (pairs != 0) for (selectors, 0..) |s, i| {
            for (descriptors, 0..) |d, j| {
                if (@as(i128, s) + d == exponent) try live.append(a, .{ .selector = i, .descriptor = j });
            }
        };
        return .{
            .allocator = a,
            .matches = try live.toOwnedSlice(a),
            .depth = depth,
            .selectors = selectors.len,
            .descriptors = descriptors.len,
        };
    }

    pub fn deinit(self: *Index) void {
        self.allocator.free(self.matches);
        self.* = undefined;
    }

    pub fn width(self: Index) usize {
        return 2 * self.depth + 1;
    }

    /// Encode the live pair of this rank into exactly width() shared cells.
    /// The fork is at the first position where rank is smaller than count.
    pub fn writeRank(self: Index, rank: usize, dst: []u1) !void {
        if (dst.len != self.width()) return error.InvalidWord;
        if (rank >= self.matches.len) return error.InvalidIndex;
        dst[0] = 1;
        for (0..self.depth) |k| {
            const shift = self.depth - 1 - k;
            const fork = bit(self.matches.len, shift) ^ bit(rank, shift);
            const idle = dst[2 * k];
            dst[2 * k + 1] = if (idle == 1) fork else bit(rank, shift);
            dst[2 * k + 2] = idle & ~fork;
        }
    }

    /// Matching and rejected pairs have distinct encodings. A rejected
    /// pair starts with zero and stores its raw index in the data cells.
    pub fn encode(self: Index, p: Pair, dst: []u1) !void {
        if (dst.len != self.width()) return error.InvalidWord;
        if (p.selector >= self.selectors or p.descriptor >= self.descriptors) return error.InvalidIndex;
        const id = p.selector * self.descriptors + p.descriptor;
        var lo: usize = 0;
        var hi = self.matches.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            const t = self.matches[mid];
            const q = t.selector * self.descriptors + t.descriptor;
            if (q == id) return self.writeRank(mid, dst);
            if (q < id) lo = mid + 1 else hi = mid;
        }
        @memset(dst, 0);
        for (0..self.depth) |k| dst[2 * k + 1] = bit(id, self.depth - 1 - k);
    }

    /// Return null for a malformed, idle or rejected packet.
    pub fn decode(self: Index, word: []const u1) ?Pair {
        if (word.len != self.width() or word[0] == 0 or word[2 * self.depth] == 1) return null;
        var rank: usize = 0;
        for (0..self.depth) |k| {
            const idle = word[2 * k];
            const data = word[2 * k + 1];
            const next = word[2 * k + 2];
            const digit = bit(self.matches.len, self.depth - 1 - k);
            if (next != (idle & ~data) or (idle & data & ~digit) != 0) return null;
            rank = (rank << 1) | (if (idle == 1) digit & ~data else data);
        }
        return self.matches[rank];
    }

    /// Emit the initial guard, transition guards and terminal guard.
    /// The caller owns dst. The result plugs directly into factor.execute.
    pub fn writeGuards(self: Index, dst: []Check) !void {
        if (dst.len != self.depth + 2) return error.InvalidShape;
        dst[0] = try Check.init(&.{cell(0)}, &.{ 0, 1 });
        for (0..self.depth) |k| {
            // 000 and 010 extend a live path. 101 preserves idle.
            // 110 forks exactly when this digit of the count is one.
            const d: i8 = bit(self.matches.len, self.depth - 1 - k);
            dst[k + 1] = try Check.init(&.{ cell(2 * k), cell(2 * k + 1), cell(2 * k + 2) }, &.{ 1, 0, 1, 0, 0, 1, d, 0 });
        }
        dst[self.depth + 1] = try Check.init(&.{cell(2 * self.depth)}, &.{ 1, 0 });
    }
};

test "every three-pin report guard agrees with exhaustive decoding" {
    const t = std.testing;
    const a = t.allocator;
    for (0..9) |n| {
        var shifts = [_]i64{1} ** 8;
        @memset(shifts[0..n], 0);
        var idx = try Index.init(a, &shifts, &.{0}, 0, .{});
        defer idx.deinit();
        try t.expectEqual(n, idx.matches.len);
        var checks: [6]Check = undefined;
        try idx.writeGuards(&checks);
        var word: [9]u1 = undefined;
        var count: usize = 0;
        for (0..512) |w| {
            for (&word, 0..) |*v, i| v.* = bit(w, i);
            const input = factor.Input{ .rail = &.{}, .shared = &word };
            const pair = idx.decode(&word);
            try t.expectEqual(pair != null, (try factor.product(&checks, input)) == 1);
            if (pair) |p| {
                var encoded: [9]u1 = undefined;
                try idx.encode(p, &encoded);
                try t.expectEqualSlices(u1, &word, &encoded);
                count += 1;
            }
        }
        try t.expectEqual(n, count);
    }
}

test "report encodes repeated exponents, extreme signed sums and rejected pairs" {
    const t = std.testing;
    const a = t.allocator;
    const s = [_]i64{ 1, 1, math.maxInt(i64), math.minInt(i64) };
    const d = [_]i64{ -1, 1, -math.maxInt(i64) };
    var idx = try Index.init(a, &s, &d, 0, .{});
    defer idx.deinit();
    try t.expectEqual(3, idx.matches.len);
    var seen = [_]bool{false} ** 512;
    var word: [9]u1 = undefined;
    var checks: [6]Check = undefined;
    try idx.writeGuards(&checks);
    for (s, 0..) |x, i| for (d, 0..) |y, j| {
        const p: Pair = .{ .selector = i, .descriptor = j };
        try idx.encode(p, &word);
        var id: usize = 0;
        for (word) |v| id = id * 2 + v;
        try t.expect(!seen[id]);
        seen[id] = true;
        const ok = @as(i128, x) + y == 0;
        try t.expectEqual(if (ok) p else null, idx.decode(&word));
        try t.expectEqual(@as(i8, @intFromBool(ok)), try factor.execute(a, &checks, .{ .rail = &.{}, .shared = &word }, .{}));
    };
    try t.expectError(error.InvalidIndex, idx.encode(.{ .selector = s.len, .descriptor = 0 }, &word));
    try t.expectError(error.InvalidDepth, Index.initWithDepth(a, &s, &d, 0, 3, .{}));
    try t.expectError(error.PairLimit, Index.init(a, &s, &d, 0, .{ .pairs = 11 }));
    var empty = try Index.init(a, &.{}, &d, 0, .{});
    defer empty.deinit();
    try t.expectEqual(1, empty.width());
    try t.expectEqual(null, empty.decode(&.{1}));
}

const max_width = 2 * @bitSizeOf(usize) + 1;

/// One bit per rail coordinate for each live pair, in Index.matches order.
/// Rail 0 is the most significant coordinate bit.
pub const Truth = struct {
    rails: usize,
    values: []const u1,

    fn stride(self: Truth, idx: Index) !usize {
        if (self.rails >= @bitSizeOf(usize)) return error.InvalidDimension;
        const n = @as(usize, 1) << @intCast(self.rails);
        if (self.values.len != try math.mul(usize, n, idx.matches.len)) return error.InvalidShape;
        return n;
    }
};

const Search = struct {
    idx: Index,
    truth: Truth,
    stride: usize,
    remaining: usize,
    fields: [3]Ref = @splat(.zero),

    fn charge(s: *Search, n: usize) !void {
        if (s.remaining < n) return error.ObservationLimit;
        s.remaining -= n;
    }

    // A rail is essential exactly when flipping it alone can change a
    // result. All such rails must occur in every realizing table.
    fn essential(s: *Search) !usize {
        var arity: usize = 0;
        for (0..s.truth.rails) |j| {
            const mask = @as(usize, 1) << @intCast(s.truth.rails - 1 - j);
            for (s.truth.values, 0..) |v, k| {
                if (k & mask != 0) continue;
                try s.charge(2);
                if (v == s.truth.values[k | mask]) continue;
                if (arity == 3) return error.UnreadableDigit;
                s.fields[arity] = .{ .rail = j };
                arity += 1;
                break;
            }
        }
        return arity;
    }

    fn table(s: *Search, arity: usize) !?Check {
        var seen = [_]bool{false} ** 8;
        var values = [_]i8{0} ** 8;
        var storage: [max_width]u1 = undefined;
        const shared = storage[0..s.idx.width()];
        for (0..s.idx.matches.len) |rank| {
            try s.idx.writeRank(rank, shared);
            for (0..s.stride) |x| {
                try s.charge(1);
                const want = s.truth.values[rank * s.stride + x];
                var id: usize = 0;
                for (s.fields[0..arity]) |ref| {
                    const value = switch (ref) {
                        .rail => |j| bit(x, s.truth.rails - 1 - j),
                        .shared => |j| shared[j],
                        else => unreachable,
                    };
                    id = 2 * id + value;
                }
                if (seen[id] and values[id] != want) return null;
                seen[id] = true;
                values[id] = want;
            }
        }
        return try Check.init(s.fields[0..arity], values[0 .. @as(usize, 1) << @intCast(arity)]);
    }

    fn choose(s: *Search, start: usize, used: usize, arity: usize) !?Check {
        if (used == arity) return s.table(arity);
        // The initial and final flags are constant on every valid word.
        var i = start;
        while (i + 1 < s.idx.width()) : (i += 1) {
            s.fields[used] = cell(i);
            if (try s.choose(i + 1, used + 1, arity)) |c| return c;
        }
        return null;
    }
};

/// Owns a complete single-worker instruction list. Guards enforce the
/// exponent filter and the last table returns one requested digit.
/// The index and truth table can be released after compilation.
pub const Digit = struct {
    allocator: A,
    checks: []const Check,
    rails: usize,
    shared: usize,
    arity: usize,
    observations: usize,
    work: factor.Work,

    /// Finds the smallest number of pins for this fixed report encoding.
    /// UnreadableDigit means every possible set of at most three pins
    /// fails. ObservationLimit means that search stopped before deciding.
    pub fn compile(a: A, idx: Index, truth: Truth, limits: Limits) !Digit {
        const stride = try truth.stride(idx);
        const work = try factor.Work.measure(idx.depth + 3, truth.rails, idx.width(), 0);
        if (work.steps > limits.worker.steps or work.words > limits.worker.words) return error.WorkerLimit;
        var s = Search{ .idx = idx, .truth = truth, .stride = stride, .remaining = limits.observations };
        const required = try s.essential();
        for (required..4) |arity| {
            const gate = try s.choose(1, required, arity) orelse continue;
            const checks = try a.alloc(Check, idx.depth + 3);
            errdefer a.free(checks);
            try idx.writeGuards(checks[0 .. idx.depth + 2]);
            checks[idx.depth + 2] = gate;
            return .{ .allocator = a, .checks = checks, .rails = truth.rails, .shared = idx.width(), .arity = arity, .observations = limits.observations - s.remaining, .work = work };
        }
        return error.UnreadableDigit;
    }

    pub fn deinit(self: *Digit) void {
        self.allocator.free(self.checks);
        self.* = undefined;
    }

    /// Run the deterministic RAM and check its trace against the kernel.
    pub fn execute(self: Digit, a: A, rail: []const u1, word: []const u1, limits: factor.Limits) !u1 {
        if (word.len != self.shared or rail.len != self.rails) return error.InvalidWord;
        return @intCast(try factor.execute(a, self.checks, .{ .rail = rail, .shared = word }, limits));
    }
};

test "report digit search includes rails and report fields and runs one RAM image" {
    const t = std.testing;
    const a = t.allocator;
    var idx = try Index.init(a, &.{ 0, 0, 7 }, &.{0}, 0, .{});
    defer idx.deinit();
    const truth = Truth{ .rails = 2, .values = &.{ 0, 1, 1, 0, 1, 0, 0, 1 } };
    var d = try Digit.compile(a, idx, truth, .{});
    defer d.deinit();
    try t.expectEqual(3, d.arity);
    var word: [5]u1 = undefined;
    for (0..3) |i| {
        try idx.encode(.{ .selector = i, .descriptor = 0 }, &word);
        for (0..4) |x| {
            const result = try d.execute(a, &.{ bit(x, 1), bit(x, 0) }, &word, .{ .steps = d.work.steps, .words = d.work.words });
            try t.expectEqual(if (i == 2) 0 else truth.values[4 * i + x], result);
        }
    }
    try t.expectError(error.WorkerLimit, d.execute(a, &.{ 0, 0 }, &word, .{ .words = d.work.words - 1 }));
    try t.expectError(error.InvalidWord, d.execute(a, &.{0}, &word, .{}));
    try t.expectError(error.WorkerLimit, Digit.compile(a, idx, truth, .{ .worker = .{ .steps = d.work.steps - 1 } }));
    try t.expectError(error.ObservationLimit, Digit.compile(a, idx, truth, .{ .observations = d.observations - 1 }));
    try t.expectError(error.InvalidShape, Digit.compile(a, idx, .{ .rails = 1, .values = &.{0} }, .{}));
}

test "report digit distinguishes impossible LUTs from exhausted searches" {
    const t = std.testing;
    const a = t.allocator;
    var idx = try Index.init(a, &.{ 0, 0 }, &.{0}, 0, .{});
    defer idx.deinit();
    const parity = [_]u1{ 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0 };
    try t.expectError(error.UnreadableDigit, Digit.compile(a, idx, .{ .rails = 3, .values = &parity }, .{}));
    try t.expectError(error.ObservationLimit, Digit.compile(a, idx, .{ .rails = 3, .values = &parity }, .{ .observations = 2 }));
    var constant = try Digit.compile(a, idx, .{ .rails = 0, .values = &.{ 1, 1 } }, .{});
    defer constant.deinit();
    try t.expectEqual(0, constant.arity);
    var word: [5]u1 = undefined;
    try idx.writeRank(1, &word);
    try t.expectEqual(1, try constant.execute(a, &.{}, &word, .{}));
    word[0] = 0;
    try t.expectEqual(0, try constant.execute(a, &.{}, &word, .{}));
}

test "report digit search covers all Boolean functions on three rail bits" {
    const t = std.testing;
    const a = t.allocator;
    var idx = try Index.init(a, &.{0}, &.{0}, 0, .{});
    defer idx.deinit();
    var word: [3]u1 = undefined;
    try idx.writeRank(0, &word);
    for (0..256) |pattern| {
        var values: [8]u1 = undefined;
        for (&values, 0..) |*v, i| v.* = bit(pattern, i);
        var d = try Digit.compile(a, idx, .{ .rails = 3, .values = &values }, .{});
        defer d.deinit();
        for (values, 0..) |want, x| {
            const input = factor.Input{ .rail = &.{ bit(x, 2), bit(x, 1), bit(x, 0) }, .shared = &word };
            try t.expectEqual(@as(i8, want), try factor.product(d.checks, input));
        }
    }
}

// The multi-table compiler keeps one extra witness bit per binary gate.
// An edge may carry a negation, which is folded into the receiving table.
const Edge = struct {
    field: Ref = .zero,
    invert: bool = false,

    fn flip(e: Edge) Edge {
        return .{ .field = e.field, .invert = !e.invert };
    }

    fn eval(e: Edge, value: u1) u1 {
        return value ^ @as(u1, @intFromBool(e.invert));
    }
};

const Builder = struct {
    a: A,
    gates: std.ArrayList(Check) = .empty,
    depth: usize,
    truth: Truth,
    limits: Limits,
    stride: usize,

    fn work(b: Builder, n: usize) !factor.Work {
        const count = try math.add(usize, n, b.depth + 3);
        const w = try factor.Work.measure(count, b.truth.rails, 2 * b.depth + 1, n);
        if (w.steps > b.limits.worker.steps or w.words > b.limits.worker.words) return error.WorkerLimit;
        return w;
    }

    fn conjunction(b: *Builder, x: Edge, y: Edge) !Edge {
        if (x.field == .zero) return if (x.invert) y else .{};
        if (y.field == .zero) return if (y.invert) x else .{};
        if (std.meta.eql(x.field, y.field)) return if (x.invert == y.invert) x else .{};
        const k = b.gates.items.len;
        _ = try b.work(k + 1);
        const out = Ref{ .private = k };
        var values: [8]i8 = undefined;
        for (&values, 0..) |*v, i| {
            const z = x.eval(bit(i, 2)) & y.eval(bit(i, 1));
            v.* = @intFromBool(z == bit(i, 0));
        }
        try b.gates.append(b.a, .{ .fields = .{ x.field, y.field, out }, .table = values });
        return .{ .field = out };
    }

    fn mux(b: *Builder, which: Ref, low: Edge, high: Edge) !Edge {
        if (std.meta.eql(low, high)) return low;
        const sel = Edge{ .field = which };
        const left = try b.conjunction(sel.flip(), low);
        const right = try b.conjunction(sel, high);
        return (try b.conjunction(left.flip(), right.flip())).flip();
    }

    fn rail(b: *Builder, values: []const u1, level: usize) error{ WorkerLimit, Overflow, OutOfMemory }!Edge {
        if (values.len == 1) return .{ .invert = values[0] == 1 };
        const mid = values.len / 2;
        const low = try b.rail(values[0..mid], level + 1);
        if (std.mem.eql(u1, values[0..mid], values[mid..])) return low;
        const high = try b.rail(values[mid..], level + 1);
        return b.mux(.{ .rail = level }, low, high);
    }

    // Once the encoding has forked, its remaining data bits are the
    // ordinary big-endian binary suffix of the rank.
    fn suffix(b: *Builder, start: usize, count: usize, level: usize) error{ WorkerLimit, Overflow, OutOfMemory }!Edge {
        if (count == 1) return b.rail(b.truth.values[start * b.stride ..][0..b.stride], 0);
        const mid = count / 2;
        const low = try b.suffix(start, mid, level + 1);
        const high = try b.suffix(start + mid, mid, level + 1);
        return b.mux(cell(2 * level + 1), low, high);
    }

    // The first 1 in the count contributes a full binary subtree.
    // Only ranks above it still wait for a fork. Skip invalid words
    // because the mandatory guard prefix already rejects them.
    fn live(b: *Builder, start: usize, count: usize) error{ WorkerLimit, Overflow, OutOfMemory }!Edge {
        if (count == 0) return .{};
        const shift = math.log2_int(usize, count);
        const full = @as(usize, 1) << shift;
        const level = b.depth - 1 - shift;
        const high = try b.suffix(start, full, level + 1);
        if (count == full) return high;
        const low = try b.live(start + full, count - full);
        return b.mux(cell(2 * level + 1), low, high);
    }
};

/// A bounded decision tree for an arbitrary finite digit table. The
/// extra cells form a uniquely determined trace. The RAM checks each
/// binary operation locally before reading the output. Unlike Digit,
/// this construction can grow linearly in the full truth table size.
pub const Circuit = struct {
    allocator: A,
    checks: []const Check,
    rails: usize,
    shared: usize,
    private: usize,
    work: factor.Work,

    pub fn compile(a: A, idx: Index, truth: Truth, limits: Limits) !Circuit {
        const stride = try truth.stride(idx);
        if (truth.values.len > limits.observations) return error.ObservationLimit;
        var b = Builder{ .a = a, .depth = idx.depth, .truth = truth, .stride = stride, .limits = limits };
        defer b.gates.deinit(a);
        _ = try b.work(0);
        const last = try b.live(0, idx.matches.len);
        const extra = b.gates.items.len;
        const work = try b.work(extra);
        const guards = idx.depth + 2;
        const checks = try a.alloc(Check, guards + extra + 1);
        errdefer a.free(checks);
        try idx.writeGuards(checks[0..guards]);
        @memcpy(checks[guards..][0..extra], b.gates.items);
        checks[guards + extra] = try Check.init(&.{last.field}, &.{ last.eval(0), last.eval(1) });
        return .{ .allocator = a, .checks = checks, .rails = truth.rails, .shared = idx.width(), .private = extra, .work = work };
    }

    pub fn deinit(self: *Circuit) void {
        self.allocator.free(self.checks);
        self.* = undefined;
    }

    pub fn trace(self: Circuit, rail: []const u1, word: []const u1, dst: []u1) !void {
        if (word.len != self.shared or rail.len != self.rails or dst.len != self.private) return error.InvalidWord;
        const start = self.checks.len - 1 - self.private;
        for (self.checks[start..][0..self.private], 0..) |g, i| {
            const x = factor.Input{ .rail = rail, .shared = word, .private = dst[0..i] };
            const left: usize = try x.value(g.fields[0]);
            const right: usize = try x.value(g.fields[1]);
            dst[i] = @intCast(g.table[4 * left + 2 * right + 1]);
        }
    }

    pub fn execute(self: Circuit, a: A, rail: []const u1, word: []const u1, limits: factor.Limits) !u1 {
        if (self.work.steps > limits.steps or self.work.words > limits.words) return error.WorkerLimit;
        const witness = try a.alloc(u1, self.private);
        defer a.free(witness);
        try self.trace(rail, word, witness);
        return @intCast(try factor.execute(a, self.checks, .{ .rail = rail, .shared = word, .private = witness }, limits));
    }
};

test "report circuit computes non-power-of-two fibers and rejects false trace bits" {
    const t = std.testing;
    const a = t.allocator;
    var shifts = [_]i64{1} ** 16;
    var word: [11]u1 = undefined;
    var values: [16 * 16]u1 = undefined;
    for (&values, 0..) |*v, i| v.* = @truncate(@popCount(i * 739 ^ (i >> 1)));
    for (0..17) |n| {
        @memset(shifts[0..n], 0);
        var idx = try Index.init(a, &shifts, &.{0}, 0, .{});
        defer idx.deinit();
        var c = try Circuit.compile(a, idx, .{ .rails = 4, .values = values[0 .. 16 * n] }, .{});
        defer c.deinit();
        try t.expect(c.private <= 3 * (values.len - 1));
        const trace = try a.alloc(u1, c.private);
        defer a.free(trace);
        for (0..16) |i| {
            try idx.encode(.{ .selector = i, .descriptor = 0 }, &word);
            for (0..16) |x| {
                const rail = [_]u1{ bit(x, 3), bit(x, 2), bit(x, 1), bit(x, 0) };
                try c.trace(&rail, &word, trace);
                const input = factor.Input{ .rail = &rail, .shared = &word, .private = trace };
                const want: i8 = if (i < n) values[16 * i + x] else 0;
                try t.expectEqual(want, try factor.product(c.checks, input));
                if (n == 5 and i == 4 and want == 1) {
                    try t.expectEqual(1, try c.execute(a, &rail, &word, .{}));
                    for (trace) |*v| {
                        v.* ^= 1;
                        try t.expectEqual(0, try factor.product(c.checks, input));
                        v.* ^= 1;
                    }
                }
            }
        }
    }
}

test "report circuit obeys measured limits and handles a constant with no traces" {
    const t = std.testing;
    const a = t.allocator;
    var idx = try Index.init(a, &.{ 1, 1 }, &.{-1}, 0, .{});
    defer idx.deinit();
    const truth = Truth{ .rails = 3, .values = &.{ 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0 } };
    var c = try Circuit.compile(a, idx, truth, .{});
    defer c.deinit();
    try t.expect(c.private > 0);
    try t.expectError(error.WorkerLimit, Circuit.compile(a, idx, truth, .{ .worker = .{ .words = c.work.words - 1 } }));
    var word: [5]u1 = undefined;
    try idx.writeRank(1, &word);
    try t.expectEqual(1, try c.execute(a, &.{ 0, 0, 0 }, &word, .{}));
    var one = try Circuit.compile(a, idx, .{ .rails = 0, .values = &.{ 1, 1 } }, .{});
    defer one.deinit();
    try t.expectEqual(0, one.private);
    try t.expectEqual(1, try one.execute(a, &.{}, &word, .{}));
}

/// Lower an ordinary truth table without report guards. All pins are
/// external inputs. The last check selects the result of the tree.
/// The caller frees the returned slice.
pub fn boolean(a: A, truth: Truth, limits: Limits) ![]Check {
    if (truth.rails >= @bitSizeOf(usize) or truth.values.len != @as(usize, 1) << @intCast(truth.rails))
        return error.InvalidShape;
    if (truth.values.len > limits.observations) return error.ObservationLimit;
    var b = Builder{ .a = a, .depth = 0, .truth = truth, .stride = truth.values.len, .limits = limits };
    defer b.gates.deinit(a);
    const last = try b.rail(truth.values, 0);
    try b.gates.append(a, try Check.init(&.{last.field}, &.{ last.eval(0), last.eval(1) }));
    return b.gates.toOwnedSlice(a);
}
