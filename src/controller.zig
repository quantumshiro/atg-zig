//! Finite §15 self-application. The deterministic RAM receives the
//! serialization of its own code and copies it to the initialization rows.
//! Selector zero denotes identity, other selectors name kept descriptors.
pub const scale = @import("feedback_budget.zig");
pub const concentrator = @import("feedback_concentrator.zig");
pub const router = @import("feedback_router.zig");
pub const balance = @import("feedback_balance.zig");
pub const packing = @import("feedback_packing.zig");
pub const jobs = @import("feedback_jobs.zig");
pub const tiles = @import("feedback_tiles.zig");
pub const trace = @import("feedback_trace.zig");
pub const transport = @import("feedback_transport.zig");
pub const side = @import("feedback_side.zig");
pub const dictionary = @import("feedback_dictionary.zig");
pub const decoder = @import("feedback_decoder.zig");
pub const factor = @import("feedback_factor.zig");
pub const reports = @import("feedback_report.zig");
pub const digit = @import("feedback_digit.zig");
pub const auto = @import("feedback_auto.zig");
pub const schema = @import("feedback_schema.zig");
pub const workers = @import("feedback_workers.zig");
pub const model = @import("feedback_plan.zig");
pub const execution = @import("feedback_execution.zig");
pub const projection = @import("feedback_projection.zig");
pub const capture = @import("feedback_capture.zig");

const std = @import("std");
test {
    std.testing.refAllDecls(@This());
}
const A = std.mem.Allocator;
const ram = @import("ram.zig");
const cert = @import("certified.zig");
const wide = @import("wide.zig");
const Sum = wide.Sum;
const rw = @import("rewire.zig");
const math = std.math;

// Data addresses 0,1 = source,destination. 2 = end, 3 = one, 4 = selector,
// 5 = exclusive limit, 6 = emitted descriptor, 7 = first advice address.
pub const code = [_]ram.Instruction{
    .{ .op = .load, .arg = 0, .indirect = true },
    .{ .op = .store, .arg = 1, .indirect = true },
    .{ .op = .load, .arg = 0 },
    .{ .op = .add, .arg = 3 },
    .{ .op = .store, .arg = 0 },
    .{ .op = .load, .arg = 1 },
    .{ .op = .add, .arg = 3 },
    .{ .op = .store, .arg = 1 },
    .{ .op = .load, .arg = 0 },
    .{ .op = .less, .arg = 2 },
    .{ .op = .branch_zero, .arg = 13 },
    .{ .op = .constant },
    .{ .op = .branch_zero, .arg = 0 },
    .{ .op = .load, .arg = 4 },
    .{ .op = .less, .arg = 5 },
    .{ .op = .branch_zero, .arg = 22 },
    .{ .op = .load, .arg = 4 },
    .{ .op = .add, .arg = 7 },
    .{ .op = .store, .arg = 0 },
    .{ .op = .load, .arg = 0, .indirect = true },
    .{ .op = .store, .arg = 6 },
    .{ .op = .accept },
    .{ .op = .reject },
};
pub const words = 2 * code.len;
const steps = 13 * words + 9;
pub fn image() [words]u128 {
    var out: [words]u128 = undefined;
    for (code, 0..) |ins, i| {
        out[2 * i] = @as(u128, @intFromEnum(ins.op)) + 16 * @as(u128, @intFromBool(ins.indirect));
        out[2 * i + 1] = ins.arg;
    }
    return out;
}
pub fn dispatch(a: A, program: [words]u128, selector: usize, advice: []const usize) !usize {
    const own = image();
    if (!std.mem.eql(u128, &program, &own)) return error.InvalidSelfImage;
    return dispatchOn(a, program, selector, advice);
}

/// The program is fixed. The image copied into the initialization
/// checks is a separate input, independent of which selector was used.
pub fn dispatchOn(a: A, source: [words]u128, selector: usize, advice: []const usize) !usize {
    return (try dispatchCopy(a, source, selector, advice)).selector;
}

pub const Copy = struct { source: [words]u128, selector: usize };

/// Return the actual initialization words from the verified writes.
pub fn dispatchCopy(a: A, source: [words]u128, selector: usize, advice: []const usize) !Copy {
    var written: [words]u128 = undefined;
    const base = 8 + 2 * words;
    const input = try a.alloc(u128, try math.add(usize, base, advice.len));
    defer a.free(input);
    @memset(input, 0);
    input[0..8].* = .{ 8, 8 + words, 8 + words, 1, selector, advice.len, 0, base };
    input[8..][0..words].* = source;
    for (input[base..], advice) |*x, val| x.* = val;
    const machine = ram.Machine{ .bits = 64, .capacity = input.len, .steps = steps, .code = &code, .input = input };
    const guesses = [_]u128{0} ** steps;
    var log = try machine.execute(a, &guesses) orelse return error.InvalidSelector;
    defer log.deinit();
    if (!try machine.verify(a, &guesses, log)) return error.InvalidTrace;
    var copied: usize = 0;
    var emitted: ?usize = null;
    for (log.accesses) |r| if (r.write) {
        const addr = r.address - words;
        if (addr >= 8 + words) {
            if (copied >= words or addr != 8 + words + copied or r.after != source[copied]) return error.InvalidSelfImage;
            written[copied] = r.after;
            copied += 1;
        } else if (addr == 6) {
            if (emitted != null or copied != words) return error.InvalidTrace;
            emitted = math.cast(usize, r.after) orelse return error.InvalidSelector;
        } else if (addr > 1) return error.InvalidTrace;
    };
    if (copied != words or emitted == null or selector >= advice.len or emitted.? != advice[selector]) return error.InvalidTrace;
    return .{ .source = written, .selector = emitted.? };
}

/// Fixed-width little-endian fields followed by checked zero padding.
/// The current controller image fits five bits per word.
pub fn sourceBits(a: A, source: [words]u128, width: u8, length: usize) ![]u1 {
    if (width == 0 or width > 64 or length < @as(usize, words) * width) return error.InvalidEncoding;
    const out = try a.alloc(u1, length);
    errdefer a.free(out);
    @memset(out, 0);
    for (source, 0..) |x, i| {
        if (x >> @intCast(width) != 0) return error.InvalidEncoding;
        for (0..width) |j| out[i * width + j] = @truncate(x >> @intCast(j));
    }
    return out;
}

pub fn sourceImage(bits: []const u1, width: u8) ![words]u128 {
    if (width == 0 or width > 64 or bits.len < @as(usize, words) * width) return error.InvalidEncoding;
    var out: [words]u128 = @splat(0);
    for (&out, 0..) |*x, i| {
        for (0..width) |j| x.* |= @as(u128, bits[i * width + j]) << @intCast(j);
    }
    for (bits[@as(usize, words) * width ..]) |v| if (v != 0) return error.InvalidEncoding;
    return out;
}

pub fn diagonal(i: usize, e: usize) bool {
    var x = i;
    for (0..e) |_| {
        if (x & 3 == 1 or x & 3 == 2) return false;
        x >>= 2;
    }
    return true;
}
pub const Report = struct {
    allocator: A,
    plans: []rw.Plan,
    reduced: []cert.Term,
    witness: cert.Certificate,
    z: []Sum,
    f: []Sum,
    selectors: usize,
    pub fn deinit(self: *Report) void {
        const a = self.allocator;
        cert.freeValues(a, self.z);
        cert.freeValues(a, self.f);
        self.witness.deinit();
        for (self.plans) |*p| p.deinit();
        a.free(self.plans);
        a.free(self.reduced);
        self.* = undefined;
    }
    pub fn verify(self: Report, a: A, terms: []const cert.Term, advice: []const rw.Options, b: cert.Budget) !void {
        if (terms.len != self.plans.len or terms.len != self.reduced.len or advice.len != terms.len) return error.InvalidShape;
        for (self.plans, terms, advice, self.reduced) |p, t, o, r| {
            try p.verify(a, t.program, o);
            const s = p.contraction.last();
            if (r.exponent != try math.add(i64, t.exponent, s.exponent) or r.program.bits != s.program.bits or
                !std.mem.eql(usize, r.program.pins, s.program.pins) or r.program.gates.len != s.program.gates.len) return error.InvalidTrace;
            for (r.program.gates, s.program.gates) |x, y| if (!std.meta.eql(x, y)) return error.InvalidTrace;
        }
        try self.witness.verify(a, self.reduced, b);
        const want = try self.witness.evaluate(a, self.reduced);
        defer cert.freeValues(a, want);
        if (want.len != self.z.len or self.f.len != want.len or self.selectors != 1 + std.mem.countScalar(bool, self.witness.kept, true)) return error.InvalidShape;
        for (want, self.f, self.z, 0..) |*v, f, z, i| {
            if (!try v.eql(a, f)) return error.CompressionMismatch;
            if (diagonal(i, b.rails)) try v.add(a, .{ .m = 1, .exp = 0 }, false);
            if (!try v.eql(a, z)) return error.IdentityMismatch;
        }
    }
};

/// All terms must expose precisely the 2E endpoint bits. Advice is
/// read-only and independent of the program image. Equal terms retain
/// their own selector. No recursive execution of the checked trace.
pub fn run(a: A, terms: []const cert.Term, advice: []const rw.Options, b: cert.Budget, trials: usize) !Report {
    if (terms.len == 0 or advice.len != terms.len or b.rails == 0 or b.rails >= @bitSizeOf(usize) / 2) return error.InvalidShape;
    const plans = try a.alloc(rw.Plan, terms.len);
    var initialized: usize = 0;
    errdefer {
        for (plans[0..initialized]) |*p| p.deinit();
        a.free(plans);
    }
    const reduced = try a.alloc(cert.Term, terms.len);
    errdefer a.free(reduced);
    for (terms, advice, plans, reduced) |t, o, *p, *r| {
        if (t.program.pins.len != 2 * b.rails) return error.InvalidShape;
        p.* = try rw.generate(a, t.program, o);
        initialized += 1;
        const s = p.contraction.last();
        r.* = .{ .program = s.program, .exponent = try math.add(i64, t.exponent, s.exponent) };
    }
    var witness = try cert.search(a, reduced, b, trials);
    errdefer witness.deinit();
    const f = try witness.evaluate(a, reduced);
    errdefer cert.freeValues(a, f);
    const z = try a.alloc(Sum, f.len);
    @memset(z, .{});
    errdefer cert.freeValues(a, z);
    const count = 1 + std.mem.countScalar(bool, witness.kept, true);
    const names = try a.alloc(usize, count);
    defer a.free(names);
    names[0] = 0;
    var j: usize = 1;
    for (witness.kept, 0..) |keep, i| if (keep) {
        names[j] = i + 1;
        j += 1;
    };
    for (0..count) |sel| {
        const out = try dispatch(a, image(), sel, names);
        if (out == 0) {
            for (z, 0..) |*s, i| if (diagonal(i, b.rails)) {
                try s.add(a, .{ .m = 1, .exp = 0 }, false);
            };
        } else {
            const term = reduced[out - 1];
            var values = try term.program.contractWide(a, false, math.maxInt(u128));
            defer values.deinit();
            for (z, values.data) |*s, m| try s.appendShifted(a, m, term.exponent, false);
        }
    }
    const report = Report{ .allocator = a, .plans = plans, .reduced = reduced, .witness = witness, .z = z, .f = f, .selectors = count };
    try report.verify(a, terms, advice, b);
    return report;
}

test "self-copy, selector rejection and integrated symbolic controller" {
    const t = std.testing;
    const a = t.allocator;
    var wrong = image();
    wrong[3] ^= 1;
    try t.expectError(error.InvalidSelfImage, dispatch(a, wrong, 0, &.{0}));
    try t.expectEqual(7, try dispatchOn(a, wrong, 0, &.{7}));
    const source = try sourceBits(a, wrong, 5, 256);
    defer a.free(source);
    try t.expectEqual(wrong, try sourceImage(source, 5));
    source[255] = 1;
    try t.expectError(error.InvalidEncoding, sourceImage(source, 5));
    try t.expectError(error.InvalidSelector, dispatch(a, image(), 1, &.{0}));
    try t.expectEqual(11, try dispatch(a, image(), 2, &.{ 0, 4, 11 }));
    const samples = @import("accelerator.zig").Samples{ .k = 1, .gap = 0.5, .flat_corners = .{ .n = 2, .data = &.{ 0, 1, 1, 0 } }, .samples = &.{.{ .n = 4, .data = &.{ 0, 1, 1, 2, 1, 0, 2, 1, 1, 2, 0, 1, 2, 1, 1, 0 } }} };
    const p = @import("program.zig").Program{ .bits = 4, .pins = &.{ 2, 3 }, .gates = &.{ .pin(0, 0), .pin(1, 0), .pin(0, 0), .pin(1, 0), .equal(2, 3) } };
    const terms = [_]cert.Term{ .{ .program = p }, .{ .program = cert.ones }, .{ .program = cert.identity, .exponent = 1000 }, .{ .program = cert.ones, .exponent = -1001 } };
    const options = [_]rw.Options{ .{ .samples = samples, .sites = &.{ 0, 1, 1, 0, 2 } }, .{ .samples = samples, .sites = &.{} }, .{ .samples = samples, .sites = &.{0} }, .{ .samples = samples, .sites = &.{} } };
    const b = try cert.Budget.theorem(1, 1, 0, 0);
    var report = try run(a, &terms, &options, b, 16);
    defer report.deinit();
    try t.expectEqual(1, report.plans[0].changes.len);
    try t.expectEqual(2, report.selectors);
    try t.expectEqual(1, report.witness.correction.len);
    // Zhat = F would put the full identity in C, violating the strict gap.
    try t.expectError(error.CorrectionExceeded, checkFrame(a, report, 1, &.{.{ .program = cert.identity }}, 0, 0, 1));
    // Zhat = Z passes the first comparison but violates the second.
    try t.expectError(error.CompressionMismatch, checkFrame(a, report, 1, &.{.{ .program = cert.identity, .exponent = 1 }}, 0, 0, 1));
    try report.z[0].add(a, .{ .m = 1, .exp = -3000 }, false);
    try t.expectError(error.IdentityMismatch, report.verify(a, &terms, &options, b));
}

/// Final numerical checks for a proposed accelerated Z. The independently
/// certified correction must come from Z - Zhat, not the earlier R - F.
/// In particular the identity branch cannot just be silently discarded.
pub fn checkFrame(a: A, r: Report, rails: usize, zhat: []const cert.Term, denominator: i64, max_value: usize, k: usize) !void {
    if (rails == 0 or rails >= @bitSizeOf(usize) / 2 or r.reduced.len != r.witness.kept.len) return error.InvalidShape;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const tmp = arena.allocator();
    const n = 2 * rails;
    const pins = try tmp.alloc(usize, n);
    for (pins, 0..) |*p, i| p.* = i;
    const pg = @import("program.zig");
    const gates = try tmp.alloc(pg.Gate, rails);
    for (gates, 0..) |*g, i| g.* = .equal(2 * i, 2 * i + 1);
    var z: std.ArrayList(cert.Term) = .empty;
    try z.append(tmp, .{ .program = .{ .bits = n, .pins = pins, .gates = gates } });
    for (r.reduced, r.witness.kept) |t, keep| if (keep) {
        try z.append(tmp, t);
    };
    var budget = try cert.Budget.theorem(rails, k, denominator, max_value);
    const E: i64 = @intCast(rails);
    budget.precision = 100 * E;
    var first = try cert.compare(a, z.items, zhat, budget);
    defer first.deinit();
    if (r.f.len != first.errors.len or r.z.len != r.f.len) return error.InvalidShape;
    const approx = try tmp.alloc(Sum, r.f.len);
    @memset(approx, .{});
    for (zhat) |t| {
        const data = try t.program.contractWide(tmp, false, math.maxInt(u128));
        for (approx, data.data) |*s, v| try s.appendShifted(tmp, v, t.exponent, false);
    }
    for (first.errors, r.z, r.f, approx, 0..) |v, orig, f, short, i| {
        var id = Sum{};
        if (diagonal(i, rails)) try id.add(tmp, .{ .m = 1, .exp = 0 }, false);
        var diff = Sum{};
        try diff.append(tmp, orig, false);
        try diff.append(tmp, f, true);
        if (!try diff.eql(tmp, id)) return error.IdentityMismatch;
        var residual = Sum{};
        try residual.append(tmp, f, false);
        try residual.append(tmp, short, true);
        var high = Sum{};
        var low = Sum{};
        for (residual.digits.items) |d| {
            const part = if (d.exp >= 20 * E) &high else &low;
            try part.add(tmp, .{ .m = d.sign, .exp = d.exp }, false);
        }
        if (!try low.small(tmp, 19 * E)) return error.CompressionMismatch;
        var g = Sum{};
        var l = Sum{};
        try g.append(tmp, v.high, false);
        try g.append(tmp, high, true);
        try l.append(tmp, v.low, false);
        try l.append(tmp, low, true);
        if (!g.divisible(20 * E) or !try l.small(tmp, 18 * E)) return error.Inaccurate;
        try id.append(tmp, g, true);
        try id.append(tmp, l, true);
        for (first.correction) |rect| if (rect.covers(i)) {
            try id.append(tmp, rect.coefficient, true);
        };
        if (id.signum() != 0) return error.IdentityMismatch;
    }
}
