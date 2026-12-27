//! A finite side program for the exterior maps of §15. It guesses an
//! old selector and a descriptor independently. Their two signed shifts
//! must sum to j₀. Pin expressions read either a literal or a bit of the
//! supplied source image. The table is fixed before that image is set.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const ram = @import("ram.zig");
const trace = @import("feedback_trace.zig");
const sort = @import("routing.zig").sort;

fn add(x: usize, y: usize) !usize {
    return math.add(usize, x, y);
}
fn mul(x: usize, y: usize) !usize {
    return math.mul(usize, x, y);
}
fn signed(x: i64) u128 {
    return @as(u64, @bitCast(x));
}

pub const Word = struct {
    length: u8,
    value: u128,

    pub fn check(w: Word) !void {
        if (w.length > 128 or (w.length < 128 and w.value >> @intCast(w.length) != 0)) return error.InvalidEncoding;
    }
    fn before(x: Word, y: Word) bool {
        return x.length < y.length or (x.length == y.length and x.value < y.value);
    }
};
pub const Label = struct { word: Word, exponent: i64 };
pub const Pair = struct { selector: usize, descriptor: usize };

pub const Pin = union(enum) {
    literal: u1,
    source: usize,

    pub fn value(p: Pin, u: []const u1) !u1 {
        return switch (p) {
            .literal => |v| v,
            .source => |i| if (i < u.len) u[i] else error.InvalidSource,
        };
    }
};

pub const Catalog = struct {
    selectors: []const Label,
    descriptors: []const Label,
    width: usize,
    /// Row-major, first old selector, then descriptor, then pin.
    pins: []const Pin,

    fn unique(a: A, labels: []const Label, fixed: bool) !void {
        if (labels.len == 0) return;
        const codes = try a.alloc(Word, labels.len);
        defer a.free(codes);
        for (labels, codes) |x, *v| {
            try x.word.check();
            if (fixed and x.word.length != labels[0].word.length) return error.InvalidEncoding;
            v.* = x.word;
        }
        try sort(Word, a, codes, Word.before);
        for (codes[1..], codes[0 .. codes.len - 1]) |x, y| if (std.meta.eql(x, y)) return error.DuplicateCode;
    }

    pub fn check(c: Catalog, a: A, length: usize) !void {
        try unique(a, c.selectors, false);
        try unique(a, c.descriptors, true);
        if (c.pins.len != try mul(try mul(c.selectors.len, c.descriptors.len), c.width)) return error.InvalidShape;
        for (c.pins) |v| if (v == .source and v.source >= length) return error.InvalidSource;
        for (c.selectors) |d| for (c.descriptors) |t| {
            _ = try math.add(i64, d.exponent, t.exponent);
        };
    }

    pub fn exponent(c: Catalog, p: Pair) !i64 {
        if (p.selector >= c.selectors.len or p.descriptor >= c.descriptors.len) return error.InvalidPair;
        return math.add(i64, c.selectors[p.selector].exponent, c.descriptors[p.descriptor].exponent);
    }

    pub fn row(c: Catalog, p: Pair) ![]const Pin {
        _ = try c.exponent(p);
        const offset = try mul(try add(try mul(p.selector, c.descriptors.len), p.descriptor), c.width);
        if (offset > c.pins.len or c.width > c.pins.len - offset) return error.InvalidShape;
        return c.pins[offset..][0..c.width];
    }

    pub fn evaluate(c: Catalog, p: Pair, u: []const u1, out: []u1) !void {
        if (out.len != c.width) return error.InvalidShape;
        for (try c.row(p), out) |x, *v| v.* = try x.value(u);
    }
};

// Mutable words 0–7 contain d, θ, pointer, shift, row, remaining,
// output pointer and spare. The fixed header begins at address 8.
pub const code = [_]ram.Instruction{
    .{ .op = .guess },                            .{ .op = .store, .arg = 0 },        .{ .op = .less, .arg = 8 },                   .{ .op = .branch_zero, .arg = 20 },
    .{ .op = .guess },                            .{ .op = .store, .arg = 1 },        .{ .op = .less, .arg = 9 },                   .{ .op = .branch_zero, .arg = 20 },
    .{ .op = .load, .arg = 0 },                   .{ .op = .add, .arg = 11 },         .{ .op = .store, .arg = 2 },                  .{ .op = .load, .arg = 2, .indirect = true },
    .{ .op = .store, .arg = 3 },                  .{ .op = .load, .arg = 1 },         .{ .op = .add, .arg = 12 },                   .{ .op = .store, .arg = 2 },
    .{ .op = .load, .arg = 2, .indirect = true }, .{ .op = .add, .arg = 3 },          .{ .op = .xor, .arg = 10 },                   .{ .op = .branch_zero, .arg = 21 },
    .{ .op = .reject },                           .{ .op = .load, .arg = 0 },         .{ .op = .add, .arg = 13 },                   .{ .op = .store, .arg = 2 },
    .{ .op = .load, .arg = 2, .indirect = true }, .{ .op = .add, .arg = 1 },          .{ .op = .store, .arg = 2 },                  .{ .op = .load, .arg = 2, .indirect = true },
    .{ .op = .store, .arg = 4 },                  .{ .op = .load, .arg = 14 },        .{ .op = .store, .arg = 5 },                  .{ .op = .branch_zero, .arg = 48 },
    .{ .op = .load, .arg = 4, .indirect = true }, .{ .op = .store, .arg = 2 },        .{ .op = .load, .arg = 2, .indirect = true }, .{ .op = .store, .arg = 6, .indirect = true },
    .{ .op = .load, .arg = 6 },                   .{ .op = .add, .arg = 15 },         .{ .op = .store, .arg = 6 },                  .{ .op = .load, .arg = 4 },
    .{ .op = .add, .arg = 15 },                   .{ .op = .store, .arg = 4 },        .{ .op = .load, .arg = 5 },                   .{ .op = .sub, .arg = 15 },
    .{ .op = .store, .arg = 5 },                  .{ .op = .branch_zero, .arg = 48 }, .{ .op = .constant },                         .{ .op = .branch_zero, .arg = 32 },
    .{ .op = .accept },
};

/// No read-only source values, public selector, or j₀ are compiled
/// into the advice. The immutable catalog remains borrowed.
pub const Template = struct {
    allocator: A,
    catalog: Catalog,
    words: []u128,
    length: usize,
    steps: usize,

    pub fn deinit(t: *Template) void {
        t.allocator.free(t.words);
        t.* = undefined;
    }

    pub fn init(a: A, c: Catalog, length: usize) !Template {
        try c.check(a, length);
        const D = c.selectors.len;
        const R = c.descriptors.len;
        const first: usize = 18;
        const second = try add(first, D);
        const directory = try add(second, R);
        const starts = try add(directory, D);
        const table = try add(starts, try mul(D, R));
        const source = try add(table, c.pins.len);
        const out = try add(source, length);
        _ = try add(out, c.width);
        const steps = try add(32, try mul(16, c.width));
        const words = try a.alloc(u128, source);
        @memset(words, 0);
        words[6] = out;
        words[8..18].* = .{ D, R, 0, first, second, directory, c.width, 1, 0, 1 };
        for (c.descriptors, 0..) |t, i| words[second + i] = signed(t.exponent);
        for (c.selectors, 0..) |v, i| {
            words[first + i] = signed(v.exponent);
            words[directory + i] = starts + i * R;
            for (0..R) |j| words[starts + i * R + j] = table + (i * R + j) * c.width;
        }
        for (c.pins, 0..) |v, i| words[table + i] = switch (v) {
            .literal => |x| 16 + @as(usize, x),
            .source => |j| source + j,
        };
        return .{ .allocator = a, .catalog = c, .words = words, .length = length, .steps = steps };
    }

    pub fn verify(t: Template, a: A) !void {
        var other = try init(a, t.catalog, t.length);
        defer other.deinit();
        if (!std.mem.eql(u128, t.words, other.words) or t.steps != other.steps) return error.InvalidAdvice;
    }

    pub fn start(t: Template, a: A, source: []const u1, j0: i64) !Session {
        if (source.len != t.length) return error.InvalidSource;
        try t.verify(a);
        const n = try add(t.words.len, t.length);
        const input = try a.alloc(u128, n);
        errdefer a.free(input);
        @memcpy(input[0..t.words.len], t.words);
        input[10] = signed(j0);
        for (input[t.words.len..], source) |*v, x| v.* = x;
        const outputs = try a.alloc(usize, t.catalog.width);
        for (outputs, 0..) |*v, j| v.* = n + j;
        return .{ .allocator = a, .catalog = t.catalog, .source = source, .target = j0, .steps = t.steps, .input = input, .outputs = outputs, .locked = .{.{ .first = 8, .count = n - 8 }} };
    }
};

pub const Session = struct {
    allocator: A,
    catalog: Catalog,
    source: []const u1,
    target: i64,
    steps: usize,
    input: []u128,
    outputs: []usize,
    locked: [1]trace.Span,

    pub fn deinit(s: *Session) void {
        s.allocator.free(s.input);
        s.allocator.free(s.outputs);
        s.* = undefined;
    }

    pub fn device(s: *const Session) trace.Device {
        return .{ .machine = .{ .bits = 64, .capacity = s.input.len + s.outputs.len, .steps = s.steps, .code = &code, .input = s.input }, .mode = .side, .outputs = s.outputs, .readonly = &s.locked };
    }

    pub fn guesses(s: Session, a: A, p: Pair) ![]u128 {
        const vector = try a.alloc(u128, s.steps);
        @memset(vector, 0);
        vector[0] = p.selector;
        vector[4] = p.descriptor;
        return vector;
    }

    /// The RAM must accept exactly the requested exponent bucket.
    /// Out-of-range guesses and a mismatched shift reach the reject row.
    pub fn issue(s: *const Session, a: A, p: Pair, b: trace.Limits) !trace.Trace {
        const guess = try s.guesses(a, p);
        defer a.free(guess);
        var receipt = try trace.Trace.issue(a, s.device(), b, guess);
        errdefer receipt.deinit();
        try s.check(p, receipt.output);
        return receipt;
    }

    fn check(s: Session, p: Pair, output: []const u1) !void {
        if (try s.catalog.exponent(p) != s.target or output.len != s.catalog.width) return error.InvalidReceipt;
        for (try s.catalog.row(p), output) |x, v| if (try x.value(s.source) != v) return error.InvalidReceipt;
    }

    pub fn verify(s: *const Session, a: A, p: Pair, b: trace.Limits, r: trace.Trace) !void {
        const guess = try s.guesses(a, p);
        defer a.free(guess);
        try s.check(p, r.output);
        try r.verify(a, s.device(), b, guess);
    }
};

test "old selectors, equal pins and arbitrary immutable source bits remain separate" {
    const t = std.testing;
    const a = t.allocator;
    const selectors = [_]Label{ .{ .word = .{ .length = 0, .value = 0 }, .exponent = -5 }, .{ .word = .{ .length = 1, .value = 0 }, .exponent = -5 } };
    const descriptors = [_]Label{ .{ .word = .{ .length = 1, .value = 0 }, .exponent = 4 }, .{ .word = .{ .length = 1, .value = 1 }, .exponent = 9 } };
    const c = Catalog{ .selectors = &selectors, .descriptors = &descriptors, .width = 3, .pins = &([_]Pin{ .{ .source = 2 }, .{ .literal = 1 }, .{ .source = 0 } } ** 4) };
    var advice = try Template.init(a, c, 5);
    defer advice.deinit();
    const limits = trace.Limits{ .tile = 64 };
    var s = try advice.start(a, &.{ 0, 1, 1, 0, 1 }, -1);
    defer s.deinit();
    const p = Pair{ .selector = 1, .descriptor = 0 };
    const q = Pair{ .selector = 0, .descriptor = 0 };
    var old = try s.issue(a, p, limits);
    defer old.deinit();
    try s.verify(a, p, limits, old);
    try t.expectEqualSlices(u1, &.{ 1, 1, 0 }, old.output);
    try t.expectError(error.InvalidState, s.verify(a, q, limits, old));
    var other = try s.issue(a, q, limits);
    defer other.deinit();
    try s.verify(a, q, limits, other);
    try t.expectEqualSlices(u1, old.output, other.output);
    try t.expectError(error.Rejected, s.issue(a, .{ .selector = 0, .descriptor = 1 }, limits));
    try t.expectError(error.Rejected, s.issue(a, .{ .selector = 2, .descriptor = 0 }, limits));
    var second = try advice.start(a, &.{ 1, 1, 0, 0, 0 }, -1);
    defer second.deinit();
    var fresh = try second.issue(a, q, limits);
    defer fresh.deinit();
    try t.expectEqualSlices(u1, &.{ 0, 1, 1 }, fresh.output);
    advice.words[8] += 1;
    try t.expectError(error.InvalidAdvice, advice.verify(a));
}
