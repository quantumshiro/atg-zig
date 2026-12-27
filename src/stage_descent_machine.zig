//! Executable §14 composition. Contract each uniform trivalent
//! stage independently, derive its descriptor controls, and compare
//! consecutive stages using the signed cut-path data of Lemma 14.1.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const stage = @import("stage.zig");
const wide = @import("wide.zig");
const change = @import("stage_descent_change.zig");
const cost = @import("stage_descent_cost.zig");
const run = @import("stage_descent_run.zig");
const lanes = @import("stage_descent_lanes.zig");
const clock = @import("stage_descent_schedule.zig");
const ledger = @import("stage_descent_ledger.zig");
const rate = @import("stage_descent_rate.zig");
const charge = @import("accelerator.zig").size;

pub const Concrete = struct {
    hardware: stage.Stage,
    descriptors: []const stage.WideDescriptor,

    pub fn fabric(c: Concrete, replicas: usize) !lanes.Fabric {
        const stride = c.hardware.pins_per_factor;
        const pins = c.hardware.block.hardware.pins.len;
        if (stride == 0 or pins % stride != 0) return error.InvalidShape;
        return lanes.Fabric.init(c.hardware.factors, pins / stride, replicas);
    }

    pub fn size(c: Concrete, a: A) !u128 {
        const lanes0 = try c.fabric(1);
        const s = c.hardware.block;
        const settings = try a.alloc(u1, s.settings.len);
        defer a.free(settings);
        @memset(settings, 0);
        var b = try s.compile(a, settings);
        defer b.deinit();
        return math.mul(u128, lanes0.factors / lanes0.slots, charge(b.program));
    }

    fn checkSource(c: Concrete, t: Concrete) !void {
        if (c.hardware.factors != t.hardware.factors or c.hardware.pins_per_factor != t.hardware.pins_per_factor)
            return error.InvalidShape;
        const x = try c.fabric(1);
        const y = try t.fabric(1);
        if (x.slots > y.slots) return error.InvalidMerger;
    }

    pub fn routed(c: Concrete, a: A, replicas: usize, controls: []const bool, remaining: *u128) !wide.Tensor {
        const f = try c.fabric(replicas);
        const per = try f.switches();
        if (controls.len != try math.mul(usize, per, c.descriptors.len)) return error.InvalidShape;
        const bits = try math.mul(usize, c.hardware.factors, c.hardware.pins_per_factor);
        if (bits >= @bitSizeOf(usize)) return error.Overflow;
        const visits = @as(u128, 1) << @intCast(bits);
        if (visits > remaining.*) return error.OperationBudgetExceeded;
        remaining.* -= visits;
        const tags = try a.alloc(usize, try math.mul(usize, f.factors, c.descriptors.len));
        defer a.free(tags);
        const routes = try a.alloc(stage.WideDescriptor, c.descriptors.len);
        defer a.free(routes);
        const labels = try a.alloc(usize, f.factors);
        defer a.free(labels);
        for (c.descriptors, routes, 0..) |d, *out, i| {
            for (labels, 0..) |*x, j| x.* = j;
            try f.apply(usize, controls[i * per ..][0..per], 1, labels);
            const order = tags[i * f.factors ..][0..f.factors];
            for (order, 0..) |*x, j| x.* = labels[try f.address(j)];
            if (!std.mem.eql(usize, order, d.order)) return error.InvalidSwitches;
            out.* = d;
            out.order = order;
        }
        return c.hardware.evaluateWideBudget(a, routes, remaining);
    }
};

/// Extra structural checks for the paper's schedule. A caller with
/// only cut-path evidence can use run.descend and run.iterate instead.
pub const Accounting = struct {
    heights: clock.Parameters,
    bounds: ledger.Bounds,
    initial: ledger.Load,
    records: []const ledger.Production,

    pub fn check(b: Accounting, a: A, source: Concrete, p: Pass) !void {
        const start = try source.fabric(1);
        const final = try p.target.fabric(1);
        if (b.bounds.block_bits != math.log2_int(usize, start.factors / start.slots) or
            b.bounds.initial_budget != p.descent.initial_budget or
            try b.bounds.pathRate() != p.descent.p.path_rate or
            b.records.len != p.descent.layers.len) return error.InvalidSchedule;
        var l = try ledger.track(a, b.heights, b.bounds, b.initial, b.records);
        defer l.deinit();
        if (l.final_block_bits != math.log2_int(usize, final.factors / final.slots)) return error.InvalidMerger;
        for (p.target.hardware.block.calls) |call| if (call.tag.height >= b.heights.cutoff)
            return error.UnresolvedCall;
        for (b.records, p.descent.layers) |r, s| if (r.volume != s.volume) return error.InvalidVolume;
    }
};

pub const Pass = struct {
    target: Concrete,
    descent: run.Descent,
    accounting: ?Accounting = null,
};

/// Enforce the exact integer step count, W₀, and size caps under
/// Y₀ = e h^A. The reduced finite examples can omit this check.
pub const Dynamics = struct {
    rates: rate.Rates,
    height_loss: u32,

    fn validate(d: Dynamics, a: A, rails: usize, passes: []const Pass, before: u128, after: u128) !void {
        const r = d.rates;
        if (r.e < rails or @as(u128, rails) * 128 < r.e) return error.InvalidRails;
        const plan = try r.plan(a, d.height_loss);
        defer a.free(plan);
        if (plan.len != passes.len) return error.InvalidStepCount;
        const start = try (clock.Factored{ .coefficient = r.e, .exponent = try math.mul(usize, r.n, d.height_loss) }).value();
        if (before > start or after > try r.target(true)) return error.SizeExceeded;
        for (plan, passes) |s, p| {
            if (s.initial_budget != p.descent.initial_budget) return error.InvalidBudget;
            if (try p.target.size(a) > s.after) return error.SizeExceeded;
        }
    }
};

pub const Limits = struct {
    rails: usize,
    axes: usize = 1,
    replicas: usize = 1,
    /// Combined bound on contractions and signed table visits.
    operations: u128 = 10_000_000,
    /// Charge one complete selector gate sequence per switched bit.
    per_selection: u32 = 1,
    max_size: ?u128 = null,
    dynamics: ?Dynamics = null,
};

pub const Report = struct {
    allocator: A,
    original: wide.Tensor,
    acceleration: run.Acceleration,
    price: cost.Cover,
    fabric: lanes.Fabric,
    controls: []bool,
    before: u128,
    after: u128,
    operations: u128,

    pub fn deinit(r: *Report) void {
        r.original.deinit();
        r.acceleration.deinit();
        r.price.deinit();
        r.allocator.free(r.controls);
        r.* = undefined;
    }

    pub fn verify(r: Report, a: A, source: Concrete, passes: []const Pass, b: Limits) !void {
        var proof = try execute(a, source, passes, b);
        defer proof.deinit();
        if (!std.meta.eql(proof.fabric, r.fabric) or proof.before != r.before or proof.after != r.after or proof.operations != r.operations)
            return error.InvalidAccounting;
        if (!std.mem.eql(bool, r.controls, proof.controls)) return error.InvalidSwitches;
        try r.original.validate();
        if (!std.mem.eql(usize, r.original.dims, proof.original.dims) or
            !try change.equal(a, r.original.data, proof.original.data)) return error.InvalidRun;
        const v = r.acceleration;
        try v.matches(a, proof.acceleration);
        try r.price.verify(a, .{ .rails = b.rails, .axes = b.axes, .denominator = v.stats.denominator }, v.diff.correction);
        if (r.price.cost.margin == 0) return error.NoStrictSaving;
    }
};

pub fn execute(a: A, source: Concrete, passes: []const Pass, b: Limits) !Report {
    if (b.per_selection == 0) return error.InvalidParameter;
    const last = if (passes.len == 0) source else passes[passes.len - 1].target;
    const fabric = try last.fabric(b.replicas);
    const before = try source.size(a);
    const selector = try math.mul(u128, b.per_selection, try fabric.selections(last.hardware.pins_per_factor));
    const after = try math.add(u128, try last.size(a), selector);
    if (b.max_size) |cap| if (after > cap) return error.SizeExceeded;
    if (b.dynamics) |d| try d.validate(a, b.rails, passes, before, after);
    const controls = try fabric.configurations(a, last.descriptors);
    errdefer a.free(controls);
    var remaining = b.operations;
    const start = try source.fabric(1);
    const initial = try start.configurations(a, source.descriptors);
    defer a.free(initial);
    var original = try source.routed(a, 1, initial, &remaining);
    errdefer original.deinit();
    const targets = try a.alloc(wide.Tensor, passes.len);
    var made: usize = 0;
    defer {
        for (targets[0..made]) |*v| v.deinit();
        a.free(targets);
    }
    const steps = try a.alloc(run.Transition, passes.len);
    defer a.free(steps);
    var current = source;
    for (passes, targets, steps, 0..) |p, *t, *s, i| {
        try current.checkSource(p.target);
        if (p.accounting) |k| try k.check(a, current, p);
        const out = if (i + 1 == passes.len) controls else try (try p.target.fabric(1)).configurations(a, p.target.descriptors);
        defer if (i + 1 != passes.len) a.free(out);
        t.* = try p.target.routed(a, if (i + 1 == passes.len) b.replicas else 1, out, &remaining);
        made += 1;
        s.* = .{ .target = t.data, .descent = p.descent };
        current = p.target;
    }
    var result = try run.iterate(a, original.data, steps, b.rails, remaining);
    errdefer result.deinit();
    remaining -= result.stats.operations;
    const price = try result.certify(a, b.axes);
    return .{ .allocator = a, .original = original, .acceleration = result, .price = price, .fabric = fabric, .controls = controls, .before = before, .after = after, .operations = b.operations - remaining };
}

test "independently evaluated trivalent stages feed the cut-path telescope" {
    const t = std.testing;
    const a = t.allocator;
    const hw = stage.Stage{ .factors = 2, .pins_per_factor = 1, .block = .{ .hardware = .{ .bits = 1, .pins = &.{0}, .gates = &.{.pin(0, 0)} } } };
    const pos = Concrete{ .hardware = hw, .descriptors = &.{.{ .order = &.{ 0, 1 }, .settings = &.{}, .exponent = 0 }} };
    const neg = Concrete{ .hardware = hw, .descriptors = &.{.{ .order = &.{ 1, 0 }, .settings = &.{}, .exponent = 0, .negative = true }} };
    const terms = [_]change.Descriptor{.{ .old = &.{ 1, 0, 0, 0 }, .exponent = 0, .settings = &.{
        .{ .increment = 1, .discard = true, .output = .{ .small = &.{ 1, 0, 0, 0 } } },
        .{ .increment = 0, .discard = false, .output = .{ .small = &.{ -1, 0, 0, 0 } } },
    } }};
    const p = change.Parameters{ .rails = 1, .path_rate = 2, .precision = 5003, .shift_rate = 1, .descriptor_bits = 2 };
    const d = run.Descent{ .p = p, .initial_budget = 1, .layers = &.{.{ .volume = 1, .descriptors = &terms }} };
    const passes = [_]Pass{ .{ .target = neg, .descent = d }, .{ .target = neg, .descent = .{ .p = p, .initial_budget = 1, .layers = &.{} } } };
    const bounds = Limits{ .rails = 1, .replicas = 2 };
    var result = try execute(a, pos, &passes, bounds);
    defer result.deinit();
    try result.verify(a, pos, &passes, bounds);
    try t.expectEqual(1, result.controls.len);
    try t.expect(result.controls[0]);
    try t.expectEqual(-1, result.acceleration.target[0].signum());
    try t.expectEqual(1, result.acceleration.diff.correction[0].valuation().?);
    try t.expectEqual(2, result.price.cost.margin);
    result.controls[0] = false;
    try t.expectError(error.InvalidSwitches, result.verify(a, pos, &passes, bounds));
    const rates = rate.Rates{ .n = 3, .e = 5, .a = try clock.Power.init(1, 1), .kappa = try clock.Power.init(1, 16), .epsilon = try clock.Power.init(1, 1) };
    const limits = Limits{ .rails = 1, .dynamics = .{ .rates = rates, .height_loss = 1 } };
    const steps = try rates.plan(a, 1);
    defer a.free(steps);
    try t.expectEqual(2, steps.len);
    var plain: [2]Pass = undefined;
    for (&plain, steps) |*pass, st| pass.* = .{ .target = pos, .descent = .{ .p = p, .initial_budget = st.initial_budget, .layers = &.{} } };
    var exact = try execute(a, pos, &plain, limits);
    defer exact.deinit();
    try exact.verify(a, pos, &plain, limits);
    plain[1].descent.initial_budget += 1;
    try t.expectError(error.InvalidBudget, execute(a, pos, &plain, limits));
    try t.expectError(error.InvalidStepCount, execute(a, pos, plain[0..1], limits));
    try t.expectError(error.SizeExceeded, execute(a, pos, &passes, .{ .rails = 1, .max_size = 0 }));
    try t.expectError(error.BrokenInterface, execute(a, pos, &.{.{ .target = pos, .descent = d }}, bounds));
}
