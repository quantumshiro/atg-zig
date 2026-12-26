//! §9.1 exact, one-descriptor accelerators. No inference of a global
//! spectral obstruction from a finite list of metrics.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const pg = @import("program.zig");
const Program = pg.Program;
const Gate = pg.Gate;
const comp = @import("compress.zig");
const Step = comp.Step;
const D = @import("algebra.zig").Dyadic;
const Tensor = @import("tensor.zig").Tensor;
const wide = @import("wide.zig");
const net = @import("network.zig");
const metric = @import("metric.zig");

/// Number of vertices and incidences, charging free wires as well.
pub fn size(p: Program) u128 {
    var n: u128 = @as(u128, p.bits) + p.gates.len;
    for (p.gates) |g| n += g.arity;
    return n;
}

fn cost(a: A, p: Program) !u128 {
    const dims = try a.alloc(usize, p.bits);
    defer a.free(dims);
    @memset(dims, 2);
    const factors = try a.alloc(net.Factor(i8), p.gates.len);
    defer a.free(factors);
    for (p.gates, factors) |*g, *f| f.* = .{ .variables = g.ids[0..g.arity], .data = g.data[0 .. @as(usize, 1) << g.arity] };
    var seq = try (net.Network(i8){ .dims = dims, .factors = factors, .outputs = p.pins }).plan(a);
    defer seq.deinit();
    return seq.operations;
}

pub const Limits = struct {
    max_pins: usize = 12,
    max_operations: u128 = 1_000_000,
    // The original order plus trials starting from other internal wires.
    orders: usize = 8,
};

pub const Result = struct {
    allocator: A,
    step: Step,
    before: u128,
    after: u128,
    trials: usize = 0,
    pub fn deinit(self: *Result) void {
        self.allocator.free(self.step.program.pins);
        self.allocator.free(self.step.program.gates);
        self.* = undefined;
    }
    fn save(self: *Result, s: Step) !void {
        const a = self.allocator;
        const pins = try a.dupe(usize, s.program.pins);
        errdefer a.free(pins);
        const gates = try a.dupe(Gate, s.program.gates);
        self.allocator.free(self.step.program.pins);
        self.allocator.free(self.step.program.gates);
        self.step = .{ .program = .{ .bits = s.program.bits, .pins = pins, .gates = gates }, .exponent = s.exponent };
    }
    pub fn evaluate(self: Result, a: A) !Tensor(D) {
        return self.step.evaluate(a);
    }
    pub fn evaluateWide(self: Result, a: A) !wide.Tensor {
        return self.step.evaluateWide(a);
    }
    pub fn verify(self: Result, a: A, p: Program) !void {
        var ref = try (Step{ .program = p, .exponent = 0 }).evaluateWide(a);
        defer ref.deinit();
        var actual = try self.evaluateWide(a);
        defer actual.deinit();
        if (!try ref.eql(actual)) return error.ContractionMismatch;
        if (self.before != try cost(a, p) or self.after != try cost(a, self.step.program) or self.after > self.before) return error.InvalidCost;
    }
    fn consider(self: *Result, ref: wide.Tensor, s: Step) !void {
        const ops = try cost(self.allocator, s.program);
        if (ops >= self.after) return;
        var actual = try s.evaluateWide(self.allocator);
        defer actual.deinit();
        if (!try ref.eql(actual)) return error.ContractionMismatch;
        try self.save(s);
        self.after = ops;
    }
};

/// Fit a single trivalent gate, possibly ignoring constant axes. A common
/// power of two is kept in the descriptor, including for signed tables.
fn synthesize(result: *Result, ref: wide.Tensor) !void {
    const n = ref.dims.len;
    var pins: [@bitSizeOf(usize)]usize = undefined;
    var ids: [3]usize = undefined;
    var count: usize = 0;
    for (0..n) |i| {
        pins[i] = i;
        const mask = @as(usize, 1) << @intCast(n - 1 - i);
        for (ref.data, 0..) |v, j| if (!try v.eql(result.allocator, ref.data[j ^ mask])) {
            if (count == 3) return;
            ids[count] = i;
            count += 1;
            break;
        };
    }
    var exponent: ?i32 = null;
    var table: [8]i8 = @splat(0);
    const rows = @as(usize, 1) << @intCast(count);
    for (0..rows) |row| {
        var j: usize = 0;
        for (ids[0..count], 0..) |id, k| j |= ((row >> @intCast(count - 1 - k)) & 1) << @intCast(n - 1 - id);
        const v = ref.data[j];
        const e = v.valuation() orelse continue;
        if (v.logFloor().? != e) return;
        const shift = math.cast(i32, e) orelse return;
        if ((exponent orelse shift) != shift) return;
        exponent = shift;
        table[row] = v.signum();
    }
    const gate = try Gate.init(ids[0..count], table[0..rows]);
    try result.consider(ref, .{ .program = .{ .bits = n, .pins = pins[0..n], .gates = if (count == 0 and table[0] == 1) &.{} else &.{gate} }, .exponent = exponent orelse 0 });
}

fn rotate(i: usize, start: usize, n: usize) usize {
    return if (i >= start) i - start else n - start + i;
}

/// Search once and reuse Result.evaluate. Compare operation upper bounds
/// per contraction, excluding search, verification and dyadic conversion.
pub fn search(a: A, p: Program, limits: Limits) !Result {
    try p.validate(a);
    if (limits.orders == 0) return error.InvalidParameter;
    if (p.pins.len > limits.max_pins or p.pins.len >= @bitSizeOf(usize)) return error.PinBudgetExceeded;
    const ops = try cost(a, p);
    if (ops > limits.max_operations) return error.OperationBudgetExceeded;
    const original = Step{ .program = p, .exponent = 0 };
    var res = Result{ .allocator = a, .step = .{ .program = .{ .bits = 0, .pins = &.{}, .gates = &.{} }, .exponent = 0 }, .before = ops, .after = ops };
    errdefer res.deinit();
    try res.save(original);
    var ref = try original.evaluateWide(a);
    defer ref.deinit();
    try synthesize(&res, ref);
    const pins = try a.alloc(usize, p.pins.len);
    defer a.free(pins);
    const gates = try a.alloc(Gate, p.gates.len);
    defer a.free(gates);
    for (0..p.bits) |start| {
        if (res.trials == limits.orders or res.after == 0) break;
        if (@import("layout.zig").contains(p.pins, start)) continue;
        res.trials += 1;
        for (p.pins, pins) |id, *v| v.* = rotate(id, start, p.bits);
        for (p.gates, gates) |g, *dst| {
            dst.* = g;
            for (dst.ids[0..g.arity]) |*v| v.* = rotate(v.*, start, p.bits);
        }
        var plan = try comp.Plan.init(a, .{ .bits = p.bits, .pins = pins, .gates = gates });
        defer plan.deinit();
        for (plan.steps[1..]) |s| try res.consider(ref, s);
    }
    return res;
}

/// Finite consequences of the assumed flat and the gap in Proposition 5.7.
/// A successful check says nothing about metrics outside 'samples'.
pub const Samples = struct {
    k: usize,
    flat_corners: metric.Metric,
    samples: []const metric.Metric,
    gap: f64,
    tolerance: f64 = 1e-10,

    pub fn check(self: Samples) !void {
        if (self.k == 0 or self.k >= @bitSizeOf(usize) - 1 or self.samples.len == 0 or
            !math.isFinite(self.gap) or self.gap <= 0 or !math.isFinite(self.tolerance) or
            self.tolerance < 0 or self.tolerance >= self.gap) return error.InvalidHypotheses;
        const n = @as(usize, 1) << @intCast(self.k);
        if (self.flat_corners.n != n) return error.InvalidShape;
        try metric.validate(self.flat_corners, self.tolerance);
        if (try metric.cubeError(self.flat_corners) > self.tolerance) return error.FlatMismatch;
        for (self.samples) |m| {
            if (m.n != 2 * n) return error.InvalidShape;
            try metric.validate(m, self.tolerance);
            if (try metric.cubeError(m) < self.gap) return error.CubeNotExcluded;
        }
    }
};

/// The global branch is an explicit counterfactual assumption, never
/// produced by the sample checker. Neither branch licenses inexact rewrites.
pub const Hypotheses = union(enum) {
    assume_modular_k_flat_and_no_next_flat: usize,
    samples: Samples,

    fn dimension(self: Hypotheses) !usize {
        switch (self) {
            .assume_modular_k_flat_and_no_next_flat => |k| {
                if (k == 0) return error.InvalidHypotheses;
                return k;
            },
            .samples => |s| {
                try s.check();
                return s.k;
            },
        }
    }
};

/// epsilon = 1/q. Use exact integer powers instead of rounding e*h^epsilon
/// upwards. Designate the first 2*k*p ordered pins as consecutive rail pairs.
pub const Parameters = struct { h: u32, K: u32, A_power: u32, q: u32, p: usize };

/// One fixed base program replicated independently T times, in T/H bundles.
/// A single descriptor, no settings, j = exponent_per_copy * 2^log_T.
/// C, G and L are identically zero, for every nonrail assignment.
pub const Family = struct {
    premise: std.meta.Tag(Hypotheses),
    plan: comp.Plan,
    log_T: u64,
    log_H: u64,
    rails_per_copy: usize,
    pub fn deinit(self: *Family) void {
        self.plan.deinit();
        self.* = undefined;
    }
    pub fn base(self: Family) Step {
        return self.plan.last();
    }
    /// Materialize a small power-of-two batch, with pins in pin-major order.
    /// The full family remains symbolic even if its exponent exceeds i32.
    pub fn batch(self: Family, a: A, lanes: usize) !Batch {
        if (lanes == 0 or !math.isPowerOfTwo(lanes) or math.log2_int(usize, lanes) > self.log_T) return error.InvalidBatch;
        const s = self.base();
        const exp = math.cast(i32, @as(i128, s.exponent) * lanes) orelse return error.Overflow;
        const shifts = try a.alloc(usize, s.program.bits);
        defer a.free(shifts);
        @memset(shifts, 0);
        return .{ .hardware = try s.program.replicate(a, lanes, shifts), .exponent = exp };
    }
};
pub const Batch = struct {
    hardware: pg.Replicas,
    exponent: i32,
    pub fn deinit(self: *Batch) void {
        self.hardware.deinit();
        self.* = undefined;
    }
    pub fn step(self: Batch) Step {
        return .{ .program = self.hardware.program, .exponent = self.exponent };
    }
};

/// Sufficient construction only. Failure to meet the size bound is explicit.
/// The formal hypotheses alone give no executable oracle for §10–14.
pub fn conditional(a: A, p: Program, hyp: Hypotheses, par: Parameters) !Family {
    const k = try hyp.dimension();
    try p.validate(a);
    if (par.h < 2 or !math.isPowerOfTwo(par.h) or par.K == 0 or par.A_power == 0 or par.q == 0 or par.p == 0 or !math.isPowerOfTwo(par.p)) return error.InvalidParameter;
    const l: u64 = math.log2_int(u32, par.h);
    const log_T = l * l * l * l;
    const log_H = l * par.K;
    const log_div = l * par.A_power;
    if (log_div > par.h or log_H > log_T or par.h - log_div >= @bitSizeOf(usize)) return error.InvalidScale;
    const P = @as(usize, 1) << @intCast(par.h - log_div);
    const rails = try math.mul(usize, k, par.p);
    if (p.pins.len != P or @as(u128, rails) * 64 > P or @as(u128, rails) * 128 < P) return error.InvalidRails;
    if (par.h < 128 and size(p) > (@as(u128, 1) << @intCast(par.h))) return error.FactorTooLarge;
    const log_bound = 3 * @as(u64, par.h);
    const max_exp: i32 = if (log_T > log_bound) 0 else if (log_bound - log_T >= 31) math.maxInt(i32) else @as(i32, 1) << @intCast(log_bound - log_T);
    var plan = try comp.Plan.initLimited(a, p, max_exp);
    errdefer plan.deinit();
    const s = plan.last();
    const limit = @as(u128, P) << @intCast(l / par.q);
    if (size(s.program) > limit) return error.NoSizeWitness;
    // j is the sum over all T copies. Check even when T is unrepresentable.
    if (s.exponent != 0 and log_T + math.log2_int_ceil(u32, @intCast(@abs(s.exponent))) > 3 * @as(u64, par.h)) return error.ExponentExceeded;
    return .{ .premise = std.meta.activeTag(hyp), .plan = plan, .log_T = log_T, .log_H = log_H, .rails_per_copy = rails };
}

test "synthesize a constant through a four-leg boundary and reuse it" {
    const t = std.testing;
    const a = t.allocator;
    const ones = [_]i8{1} ** 8;
    const p = Program{ .bits = 5, .pins = &.{ 0, 1, 3, 4 }, .gates = &.{ try Gate.init(&.{ 0, 1, 2 }, &ones), try Gate.init(&.{ 2, 3, 4 }, &ones) } };
    var result = try search(a, p, .{});
    defer result.deinit();
    try result.verify(a, p);
    try t.expectEqual(0, result.after);
    try t.expectEqual(1, result.step.exponent);
    try t.expectEqual(0, result.step.program.gates.len);
    result.step.exponent = 2;
    try t.expectError(error.ContractionMismatch, result.verify(a, p));
    try t.expectError(error.PinBudgetExceeded, search(a, p, .{ .max_pins = 3 }));
    try t.expectError(error.OperationBudgetExceeded, search(a, p, .{ .max_operations = 1 }));
}
test "search keeps the original if no cheaper candidate exists" {
    const t = std.testing;
    const a = t.allocator;
    const p = Program{ .bits = 2, .pins = &.{ 1, 0 }, .gates = &.{.equal(0, 1)} };
    var result = try search(a, p, .{});
    defer result.deinit();
    try result.verify(a, p);
    try t.expectEqual(result.before, result.after);
}
test "symbolic T and H, conditional limits and finite counterexample" {
    const t = std.testing;
    const a = t.allocator;
    const line = metric.Metric{ .n = 2, .data = &.{ 0, 1, 1, 0 } };
    const taxicab = metric.Metric{ .n = 4, .data = &.{ 0, 1, 1, 2, 1, 0, 2, 1, 1, 2, 0, 1, 2, 1, 1, 0 } };
    var hyp = Samples{ .k = 1, .flat_corners = line, .samples = &.{taxicab}, .gap = 0.5 };
    var pins: [64]usize = undefined;
    for (&pins, 0..) |*pin, i| pin.* = i;
    const p = Program{ .bits = 65, .pins = &pins, .gates = &.{ .equal(0, 64), .equal(64, 1) } };
    var par = Parameters{ .h = 16, .K = 4, .A_power = 2, .q = 4, .p = 2 };
    // h=16, A=2 gives P=256. h=8, A=1 gives P=32, too few rails.
    var full: [256]usize = undefined;
    for (&full, 0..) |*pin, i| pin.* = i;
    const input = Program{ .bits = 257, .pins = &full, .gates = &.{ .equal(0, 256), .equal(256, 1) } };
    try t.expectError(error.InvalidRails, conditional(a, p, .{ .samples = hyp }, par));
    var family = try conditional(a, input, .{ .samples = hyp }, par);
    defer family.deinit();
    try t.expectEqual(256, family.log_T);
    try t.expectEqual(16, family.log_H);
    try t.expectEqual(1, family.base().program.gates.len);
    var batch = try family.batch(a, 2);
    defer batch.deinit();
    try t.expectEqual(512, batch.hardware.program.pins.len);
    try t.expectEqual(2, batch.hardware.program.gates.len);
    var assumed = try conditional(a, input, .{ .assume_modular_k_flat_and_no_next_flat = 1 }, par);
    defer assumed.deinit();
    try t.expect(assumed.premise != family.premise);
    const extra = Program{ .bits = 258, .pins = &full, .gates = input.gates };
    var capped = try conditional(a, extra, .{ .samples = hyp }, par);
    defer capped.deinit();
    try t.expectEqual(0, capped.base().exponent);
    try t.expectEqual(257, capped.base().program.bits);
    try t.expectEqual(1, capped.base().program.gates.len);
    par.q = 5;
    try t.expectError(error.NoSizeWitness, conditional(a, input, .{ .samples = hyp }, par));
    const d = @sqrt(@as(f64, 2));
    const square = metric.Metric{ .n = 4, .data = &.{ 0, 1, 1, d, 1, 0, d, 1, 1, d, 0, 1, d, 1, 1, 0 } };
    hyp.samples = &.{square};
    try t.expectError(error.CubeNotExcluded, conditional(a, input, .{ .samples = hyp }, par));
}

test "signed synthesis across nonadjacent pins and free axes" {
    const t = std.testing;
    const a = t.allocator;
    const p = Program{ .bits = 6, .pins = &.{ 3, 0, 4, 1, 2 }, .gates = &.{ .sign(4), .sign(3), .sign(2) } };
    var result = try search(a, p, .{});
    defer result.deinit();
    try result.verify(a, p);
    try t.expectEqual(1, result.step.exponent);
    try t.expectEqual(1, result.step.program.gates.len);
    try t.expectEqualSlices(usize, &.{ 0, 2, 4 }, &result.step.program.gates[0].ids);
    try t.expect(result.after < result.before);
}

test "orders remain exact on signed programs with all four pins essential" {
    const t = std.testing;
    const a = t.allocator;
    const p = Program{ .bits = 7, .pins = &.{ 3, 1, 4, 0 }, .gates = &.{ .equal(0, 5), .binary(1, 5, 2, .xor), .copy(2, 3, 6), .equal(6, 4) } };
    var result = try search(a, p, .{ .orders = 2 });
    defer result.deinit();
    try result.verify(a, p);
    try t.expectEqual(2, result.trials);
    try t.expect(result.after < result.before);
    try t.expectEqual(2, result.step.program.gates.len);
}

test "scalar and zero synthesis, including an empty program" {
    const t = std.testing;
    const a = t.allocator;
    for ([_]Program{ .{ .bits = 0, .pins = &.{}, .gates = &.{} }, .{ .bits = 1, .pins = &.{}, .gates = &.{.sign(0)} } }) |p| {
        var result = try search(a, p, .{});
        defer result.deinit();
        try result.verify(a, p);
    }
}

test "exact synthesis and streamed completion with more than 128 path bits" {
    const a = std.testing.allocator;
    const p = Program{ .bits = 132, .pins = &.{ 0, 1 }, .gates = &.{.sign(0)} };
    var res = try search(a, p, .{ .orders = 1 });
    defer res.deinit();
    try res.verify(a, p);
    try std.testing.expect(res.after < res.before);
    var result = try res.evaluateWide(a);
    defer result.deinit();
    for (result.data, 0..) |x, i| {
        try std.testing.expectEqual(130, x.valuation().?);
        try std.testing.expectEqual(if (i < 2) @as(i8, 1) else -1, x.signum());
    }
    var plan = try comp.Plan.init(a, p);
    defer plan.deinit();
    var y = try comp.finishWide(a, plan, 1);
    defer y.deinit();
    try std.testing.expect(try result.eql(y));
}
