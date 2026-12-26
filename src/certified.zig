//! Finite §9.1 witnesses for signed sums, including nonzero C, G and L.
//! Leading nonrail assignments are separate slices. The last 2E pins
//! are rail endpoints. Each rectangle factors into one vector per pin.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const wide = @import("wide.zig");
const Sum = wide.Sum;
const pg = @import("program.zig");
const size = @import("accelerator.zig").size;
pub const Term = struct { program: pg.Program, exponent: i64 = 0 };
pub const Budget = struct {
    rails: usize,
    k: usize = 1,
    precision: i64,
    denominator: i64 = 0,
    max_value: usize = 0,
    allow_c: bool = true,
    max_pins: usize = 12,
    pub fn theorem(rails: usize, k: usize, denominator: i64, max_value: usize) !Budget {
        if (rails == 0 or rails >= @bitSizeOf(usize) / 2) return error.InvalidRails;
        return .{ .rails = rails, .k = k, .precision = @intCast(1000 * rails), .denominator = denominator, .max_value = max_value };
    }
    fn validate(b: Budget, pins: usize) !void {
        if (b.rails == 0 or b.k == 0 or b.k > b.rails or b.rails > pins / 2 or pins >= @bitSizeOf(usize) or pins > b.max_pins) return error.InvalidRails;
        if (b.precision <= 0 or b.denominator < 0 or b.max_value >= 2 * b.rails) return error.InvalidPrecision;
    }
};
pub const Rectangle = struct {
    slice: usize,
    mask: usize,
    value: usize,
    coefficient: Sum,
    pub fn covers(r: Rectangle, x: usize) bool {
        return x & r.mask == r.value;
    }
};
pub const Entry = struct { high: Sum = .{}, low: Sum = .{} };
pub const Certificate = struct {
    arena: std.heap.ArenaAllocator,
    kept: []const bool,
    errors: []const Entry,
    correction: []const Rectangle,
    upper: usize,
    before: u128,
    after: u128,
    pub fn deinit(self: *Certificate) void {
        self.arena.deinit();
        self.* = undefined;
    }
    pub fn verify(self: Certificate, a: A, terms: []const Term, b: Budget) !void {
        var pool = std.heap.ArenaAllocator.init(a);
        defer pool.deinit();
        const tmp = pool.allocator();
        const data = try tables(tmp, terms, b);
        try self.replay(tmp, terms, data, b);
    }
    fn replay(self: Certificate, a: A, terms: []const Term, data: []const []const Sum, b: Budget) !void {
        const n = data[0].len;
        if (self.kept.len != terms.len or self.errors.len != n) return error.InvalidCertificate;
        const width = @as(usize, 1) << @intCast(2 * b.rails);
        if (try bound(a, self.correction, n / width, width, b) != self.upper) return error.InvalidBound;
        const weight = try costs(terms, self.kept);
        if (weight.before != self.before or weight.after != self.after) return error.InvalidCost;
        for (self.errors, 0..) |v, i| {
            for ([_]Sum{ v.high, v.low }) |s| try checkDigits(s);
            if (!v.high.divisible(b.precision) or !try v.low.small(a, b.precision)) return error.Inaccurate;
            var delta = Sum{};
            for (terms, data, self.kept) |t, row, keep| if (!keep) {
                try delta.appendShifted(a, row[i], t.exponent, false);
            };
            try delta.append(a, v.high, true);
            try delta.append(a, v.low, true);
            for (self.correction) |r| if (r.slice == i / width and r.covers(i % width)) {
                try delta.append(a, r.coefficient, true);
            };
            if (delta.signum() != 0) return error.InvalidCertificate;
        }
    }
    /// Execute the reduced descriptor sum alone. Caller owns the returned
    /// sparse sums and their digits. Input programs must remain unchanged.
    pub fn evaluate(self: Certificate, a: A, terms: []const Term) ![]Sum {
        if (terms.len != self.kept.len) return error.InvalidShape;
        const out = try a.alloc(Sum, self.errors.len);
        @memset(out, .{});
        errdefer freeValues(a, out);
        for (terms, self.kept) |t, keep| if (keep) {
            var raw = try t.program.contractWide(a, false, math.maxInt(u128));
            defer raw.deinit();
            if (raw.data.len != out.len) return error.InvalidShape;
            for (out, raw.data) |*s, m| try s.appendShifted(a, m, t.exponent, false);
        };
        return out;
    }
};
pub fn freeValues(a: A, out: []Sum) void {
    for (out) |*v| v.deinit(a);
    a.free(out);
}
fn checkDigits(s: Sum) !void {
    try s.validate();
}
// A rank-r sum is a restriction of a common r-valued label. Distribute
// it by a star on the 2k terminals with each edge of length at most 2.
fn bound(a: A, rs: []const Rectangle, slices: usize, width: usize, b: Budget) !usize {
    if (!b.allow_c and rs.len != 0) return error.CorrectionExceeded;
    const count = try a.alloc(usize, slices);
    @memset(count, 0);
    var upper: usize = 0;
    for (rs) |r| {
        if (r.slice >= slices or r.mask >= width or (r.value & ~r.mask) != 0) return error.InvalidRectangle;
        try checkDigits(r.coefficient);
        if (!r.coefficient.divisible(-b.denominator)) return error.HeightExceeded;
        count[r.slice] += 1;
        upper = @max(upper, 2 * (2 * b.k - 1) * @as(usize, math.log2_int_ceil(usize, count[r.slice])));
        if (upper > b.max_value) return error.CorrectionExceeded;
    }
    return upper;
}
fn tables(a: A, terms: []const Term, b: Budget) ![]const []const Sum {
    if (terms.len == 0) return error.EmptySet;
    const pins = terms[0].program.pins.len;
    try b.validate(pins);
    const data = try a.alloc([]const Sum, terms.len);
    for (terms, data) |t, *row| {
        if (t.program.pins.len != pins) return error.InvalidShape;
        row.* = (try t.program.contractWide(a, false, math.maxInt(u128))).data;
    }
    return data;
}
const Costs = struct { before: u128 = 0, after: u128 = 0 };
fn costs(terms: []const Term, kept: []const bool) !Costs {
    var c = Costs{};
    for (terms, kept) |t, keep| {
        const w = size(t.program) + 1;
        c.before = try math.add(u128, c.before, w);
        if (keep) c.after = try math.add(u128, c.after, w);
    }
    return c;
}
fn build(a: A, terms: []const Term, data: []const []const Sum, kept: []const bool, b: Budget) !Certificate {
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    const tmp = arena.allocator();
    const entries = try tmp.alloc(Entry, data[0].len);
    @memset(entries, .{});
    const width = @as(usize, 1) << @intCast(2 * b.rails);
    var rs: std.ArrayList(Rectangle) = .empty;
    for (entries, 0..) |*v, i| {
        var total = Sum{};
        for (terms, data, kept) |t, row, keep| if (!keep) {
            try total.appendShifted(tmp, row[i], t.exponent, false);
        };
        // First try C = 0. Centering recovers values such as 2^p − 2^(-p)
        // independently of the signed-digit representation of the total.
        var c = try total.residue(tmp, b.precision);
        v.high = total;
        try v.high.append(tmp, c, true);
        if (try c.small(tmp, b.precision)) {
            v.low = c;
            continue;
        }
        if (!b.allow_c) return error.CorrectionExceeded;
        v.low = try c.centered(tmp, -b.denominator);
        if (!try v.low.small(tmp, b.precision)) return error.HeightExceeded;
        try c.append(tmp, v.low, true);
        var r = Rectangle{ .slice = i / width, .mask = width - 1, .value = i % width, .coefficient = c };
        while (rs.getLastOrNull()) |prev| {
            const diff = r.value ^ prev.value;
            if (prev.slice != r.slice or prev.mask != r.mask or diff == 0 or !math.isPowerOfTwo(diff) or !try c.eql(tmp, prev.coefficient)) break;
            _ = rs.pop();
            r.mask &= ~diff;
            r.value &= r.mask;
        }
        try rs.append(tmp, r);
    }
    const cost = try costs(terms, kept);
    const cert = Certificate{ .arena = undefined, .kept = try tmp.dupe(bool, kept), .errors = entries, .correction = rs.items, .upper = try bound(tmp, rs.items, entries.len / width, width, b), .before = cost.before, .after = cost.after };
    var out = cert;
    out.arena = arena;
    return out;
}
/// Try every subset up to an explicit limit, then greedy deletion. Keep
/// multiplicities. Failed numerical/spectral budgets never become successes.
pub fn search(a: A, terms: []const Term, b: Budget, trials: usize) !Certificate {
    if (trials == 0) return error.InvalidParameter;
    var pool = std.heap.ArenaAllocator.init(a);
    defer pool.deinit();
    const tmp = pool.allocator();
    const data = try tables(tmp, terms, b);
    const flags = try tmp.alloc(bool, terms.len);
    @memset(flags, true);
    var best = try build(a, terms, data, flags, b);
    errdefer best.deinit();
    const exhaustive = terms.len < @bitSizeOf(usize) and (@as(usize, 1) << @intCast(terms.len)) <= trials;
    const n = if (exhaustive) @as(usize, 1) << @intCast(terms.len) else @min(trials, terms.len);
    for (0..n) |j| {
        if (exhaustive) {
            for (flags, 0..) |*f, i| f.* = (j >> @intCast(i)) & 1 != 0;
        } else {
            @memcpy(flags, best.kept);
            flags[j] = false;
        }
        if ((try costs(terms, flags)).after >= best.after) continue;
        const next = build(a, terms, data, flags, b) catch |err| switch (err) {
            error.HeightExceeded, error.CorrectionExceeded => continue,
            else => return err,
        };
        best.deinit();
        best = next;
        if (best.after == 0) break;
    }
    try best.replay(tmp, terms, data, b);
    return best;
}

pub const identity = pg.Program{ .bits = 2, .pins = &.{ 0, 1 }, .gates = &.{.equal(0, 1)} };
pub const ones = pg.Program{ .bits = 2, .pins = &.{ 0, 1 }, .gates = &.{} };
test "one retained identity, rank-one correction, two distant error scales" {
    const t = std.testing;
    const a = t.allocator;
    const terms = [_]Term{ .{ .program = identity }, .{ .program = ones }, .{ .program = ones, .exponent = 1000000000 }, .{ .program = identity, .exponent = -1000000000 } };
    const b = try Budget.theorem(1, 1, 0, 0);
    var cert = try search(a, &terms, b, 16);
    defer cert.deinit();
    try cert.verify(a, &terms, b);
    try t.expectEqualSlices(bool, &.{ true, false, false, false }, cert.kept);
    try t.expectEqual(1, cert.correction.len);
    try t.expectEqual(0, cert.correction[0].mask);
    var result = try cert.evaluate(a, &terms);
    defer freeValues(a, result);
    try t.expectEqual(0, result[1].signum());
    cert.errors[0].low.digits.items[0].exp += 1;
    try t.expectError(error.InvalidCertificate, cert.verify(a, &terms, b));
}
test "combined low overflow, per-slice height and rank limits" {
    const t = std.testing;
    const a = t.allocator;
    var b = try Budget.theorem(1, 1, 0, 0);
    const terms = [_]Term{ .{ .program = ones, .exponent = -1000 }, .{ .program = ones, .exponent = -1001 } };
    var cert = try search(a, &terms, b, 4);
    defer cert.deinit();
    try t.expect(cert.kept[0] != cert.kept[1]);
    const p = pg.Program{ .bits = 3, .pins = &.{ 0, 1, 2 }, .gates = &.{.sign(0)} };
    const half = [_]Term{.{ .program = p, .exponent = -1 }};
    var exact = try search(a, &half, b, 2);
    defer exact.deinit();
    try t.expect(exact.kept[0]);
    b.denominator = 1;
    var split = try search(a, &half, b, 2);
    defer split.deinit();
    try t.expectEqual(2, split.correction.len);
    try t.expectEqual(0, split.after);
    b.allow_c = false;
    try t.expectError(error.CorrectionExceeded, split.verify(a, &half, b));
}

/// Compare independently supplied programs (not necessarily subsets).
/// Build a zero-target certificate for the signed concatenation.
fn difference(tmp: A, source: []const Term, target: []const Term) ![]Term {
    if (source.len == 0) return error.EmptySet;
    const terms = try tmp.alloc(Term, try math.add(usize, source.len, target.len));
    @memcpy(terms[0..source.len], source);
    for (target, terms[source.len..]) |t, *r| {
        const gates = try tmp.alloc(pg.Gate, try math.add(usize, t.program.gates.len, 1));
        @memcpy(gates[0..t.program.gates.len], t.program.gates);
        gates[gates.len - 1] = try pg.Gate.init(&.{}, &.{-1});
        r.* = t;
        r.program.gates = gates;
    }
    return terms;
}
pub fn compare(a: A, source: []const Term, target: []const Term, b: Budget) !Certificate {
    var pool = std.heap.ArenaAllocator.init(a);
    defer pool.deinit();
    const tmp = pool.allocator();
    const terms = try difference(tmp, source, target);
    const data = try tables(tmp, terms, b);
    const flags = try tmp.alloc(bool, terms.len);
    @memset(flags, false);
    var out = try build(a, terms, data, flags, b);
    errdefer out.deinit();
    try out.replay(tmp, terms, data, b);
    return out;
}
pub fn verifyDifference(a: A, w: Certificate, source: []const Term, target: []const Term, b: Budget) !void {
    var pool = std.heap.ArenaAllocator.init(a);
    defer pool.deinit();
    if (std.mem.indexOfScalar(bool, w.kept, true) != null) return error.InvalidCertificate;
    try w.verify(a, try difference(pool.allocator(), source, target), b);
}

test "different fixed hardware, correction at a single endpoint assignment" {
    const t = std.testing;
    const a = t.allocator;
    const source = [_]Term{.{ .program = .{ .bits = 2, .pins = &.{ 0, 1 }, .gates = &.{try pg.Gate.init(&.{ 0, 1 }, &.{ 0, 1, 1, 1 })} } }};
    const target = [_]Term{.{ .program = ones }};
    const b = try Budget.theorem(1, 1, 0, 0);
    var w = try compare(a, &source, &target, b);
    defer w.deinit();
    try verifyDifference(a, w, &source, &target, b);
    try t.expectEqual(3, w.correction[0].mask);
    try t.expectEqual(-1, w.correction[0].coefficient.signum());
    try t.expectError(error.InvalidCertificate, verifyDifference(a, w, &target, &source, b));
}

pub const Replacement = struct {
    allocator: A,
    target: Term,
    proof: Certificate,
    pub fn deinit(self: *Replacement) void {
        self.allocator.free(self.target.program.pins);
        self.allocator.free(self.target.program.gates);
        self.proof.deinit();
        self.* = undefined;
    }
    pub fn verify(self: Replacement, a: A, source: Term, b: Budget) !void {
        if (size(self.target.program) > size(source.program)) return error.InvalidCost;
        try verifyDifference(a, self.proof, &.{source}, &.{self.target}, b);
    }
};

/// Try deleting individual gates, then eliminate newly free wires.
/// Check each cumulative error against the unmodified source.
pub fn shorten(a: A, source: Term, b: Budget, limit: usize) !Replacement {
    try b.validate(source.program.pins.len);
    try source.program.validate(a);
    if (limit == 0) return error.InvalidParameter;
    const pins = try a.dupe(usize, source.program.pins);
    errdefer a.free(pins);
    var gates = try a.dupe(pg.Gate, source.program.gates);
    errdefer a.free(gates);
    var best = Term{ .program = .{ .bits = source.program.bits, .pins = pins, .gates = gates }, .exponent = source.exponent };
    var proof = try compare(a, &.{source}, &.{best}, b);
    errdefer proof.deinit();
    var index: usize = 0;
    var tried: usize = 0;
    while (index < gates.len and tried < limit) : (tried += 1) {
        const trial = try a.alloc(pg.Gate, gates.len - 1);
        defer a.free(trial);
        @memcpy(trial[0..index], gates[0..index]);
        @memcpy(trial[index..], gates[index + 1 ..]);
        var plan = try @import("compress.zig").Plan.init(a, .{ .bits = best.program.bits, .pins = pins, .gates = trial });
        defer plan.deinit();
        const last = plan.last();
        const candidate = Term{ .program = last.program, .exponent = try math.add(i64, best.exponent, last.exponent) };
        var next = compare(a, &.{source}, &.{candidate}, b) catch |err| switch (err) {
            error.HeightExceeded, error.Inaccurate, error.CorrectionExceeded => {
                index += 1;
                continue;
            },
            else => return err,
        };
        errdefer next.deinit();
        const saved = try a.dupe(pg.Gate, candidate.program.gates);
        a.free(gates);
        gates = saved;
        @memcpy(pins, candidate.program.pins);
        best = .{ .program = .{ .bits = candidate.program.bits, .pins = pins, .gates = gates }, .exponent = candidate.exponent };
        proof.deinit();
        proof = next;
        index = 0;
    }
    return .{ .allocator = a, .target = best, .proof = proof };
}

test "gate deletion checks the total correction against the original" {
    const t = std.testing;
    const a = t.allocator;
    const source = Term{ .program = .{ .bits = 2, .pins = &.{ 0, 1 }, .gates = &.{ .pin(0, 0), .pin(1, 0) } } };
    const b = try Budget.theorem(1, 1, 0, 0);
    var best = try shorten(a, source, b, 8);
    defer best.deinit();
    try best.verify(a, source, b);
    try t.expectEqual(1, best.target.program.gates.len);
    try t.expectEqual(1, best.proof.correction.len);
    var strict = b;
    strict.allow_c = false;
    var unchanged = try shorten(a, source, strict, 8);
    defer unchanged.deinit();
    try t.expectEqual(2, unchanged.target.program.gates.len);
}

test "large path counts, centered high wrap and fractional-grid rounding" {
    const a = std.testing.allocator;
    const large = pg.Program{ .bits = 202, .pins = &.{ 0, 1 }, .gates = &.{.equal(0, 1)} };
    const b = try Budget.theorem(1, 1, 0, 0);
    var value = try search(a, &.{.{ .program = large }}, b, 2);
    defer value.deinit();
    const y = try value.evaluate(a, &.{.{ .program = large }});
    defer freeValues(a, y);
    try std.testing.expectEqual(200, y[0].valuation().?);
    try std.testing.expectEqual(0, y[1].signum());

    // 2^p − 2^(−p), deliberately written with adjacent positive units.
    var wrap: [2000]Term = undefined;
    for (&wrap, 0..) |*t, i| t.* = .{ .program = ones, .exponent = @as(i64, @intCast(i)) - 1000 };
    var no_c = b;
    no_c.allow_c = false;
    var cert = try compare(a, &wrap, &.{}, no_c);
    defer cert.deinit();
    try verifyDifference(a, cert, &wrap, &.{}, no_c);
    try std.testing.expectEqual(1000, cert.errors[0].high.valuation().?);
    try std.testing.expectEqual(-1000, cert.errors[0].low.valuation().?);
    try std.testing.expectEqual(-1, cert.errors[0].low.signum());
    try std.testing.expectEqual(0, cert.correction.len);

    var grid = b;
    grid.denominator = 2;
    grid.precision = 5;
    const seven = [_]Term{ .{ .program = ones, .exponent = -3 }, .{ .program = ones, .exponent = -4 }, .{ .program = ones, .exponent = -5 } };
    var rounded = try compare(a, &seven, &.{}, grid);
    defer rounded.deinit();
    try std.testing.expectEqual(-2, rounded.correction[0].coefficient.valuation().?);
    try std.testing.expectEqual(-1, rounded.errors[0].low.signum());
    try verifyDifference(a, rounded, &seven, &.{}, grid);
}
