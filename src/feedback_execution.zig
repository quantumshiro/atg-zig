//! Execute the identity and compressed branches with one fixed source.
//! Public selectors never choose an old witness. For each public term
//! the old pairs are checked by independent signed RAM side receipts.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const controller = @import("controller.zig");
const plans = @import("feedback_plan.zig");
const jobs = @import("feedback_jobs.zig");
const side = @import("feedback_side.zig");
const workers = @import("feedback_workers.zig");
const change = @import("stage_descent_change.zig");
const Sum = @import("wide.zig").Sum;

pub const Limits = struct {
    model: plans.Limits = .{},
    workers: workers.Limits = .{ .trace = .{ .tile = 1024 } },
    source_width: u8 = 5,
    source_length: usize = 256,
    /// Checked visits across rail, old-pair and hidden assignments.
    assignments: u128 = 1_000_000,
    receipts: usize = 1_000,
};

pub const Statistics = struct {
    selectors: usize = 0,
    receipts: usize = 0,
    peak_active: usize = 0,
    peak_worker_work: usize = 0,
    peak_description: usize = 0,
    assignments: u128 = 0,
    copied_words: usize = 0,
    self_applied: bool = false,
};

pub const Report = struct {
    arena: std.heap.ArenaAllocator,
    comparison: plans.Result,
    z: []Sum,
    stats: Statistics,

    pub fn deinit(r: *Report) void {
        r.comparison.deinit();
        r.arena.deinit();
        r.* = undefined;
    }

    pub fn identity(r: Report, a: A, rails: usize) !void {
        if (rails == 0 or rails >= @bitSizeOf(usize) / 2 or r.z.len != @as(usize, 1) << @intCast(2 * rails) or
            r.comparison.reduced.len != r.z.len) return error.InvalidShape;
        for (r.z, r.comparison.reduced, 0..) |x, y, i| {
            try x.validate();
            try y.validate();
            var diff = try x.clone(a);
            defer diff.deinit(a);
            try diff.append(a, y, true);
            if (controller.diagonal(i, rails)) try diff.add(a, .{ .m = 1, .exp = 0 }, true);
            if (diff.signum() != 0) return error.IdentityMismatch;
        }
    }

    pub fn verify(r: Report, a: A, h: jobs.Hardware, m: plans.Model, b: Limits) !void {
        try r.identity(a, m.rails);
        try r.comparison.verify(a, m, b.model);
        var actual = try run(a, h, m, b);
        defer actual.deinit();
        if (!std.meta.eql(r.stats, actual.stats) or !try change.equal(a, r.z, actual.z)) return error.InvalidReport;
    }
};

/// Independent of the read-only source value. Only the public key
/// position is supplied. A separate status distinguishes illegal codes.
pub const Advice = struct {
    allocator: A,
    names: []usize,

    pub fn deinit(v: *Advice) void {
        v.allocator.free(v.names);
        v.* = undefined;
    }

    pub fn init(a: A, m: plans.Model) !Advice {
        const bits = m.selectorBits();
        if (bits >= @bitSizeOf(usize)) return error.Overflow;
        const out = try a.alloc(usize, @as(usize, 1) << @intCast(bits));
        errdefer a.free(out);
        @memset(out, math.maxInt(usize));
        out[0] = 0;
        for (m.settings, 0..) |s, i| if (s.classify(m.rails) == .keep) {
            const v = try m.encode(i);
            out[@intCast(v.value)] = i + 1;
        };
        return .{ .allocator = a, .names = out };
    }

    pub fn select(v: Advice, a: A, m: plans.Model, source: [controller.words]u128, code: side.Word) !?usize {
        return (try v.load(a, m, source, code)).id;
    }

    pub const Choice = struct { source: [controller.words]u128, id: ?usize };
    pub fn load(v: Advice, a: A, m: plans.Model, source: [controller.words]u128, code: side.Word) !Choice {
        try code.check();
        if (code.length != m.selectorBits() or code.value >= v.names.len) return error.InvalidSelector;
        const output = try controller.dispatchCopy(a, source, @intCast(code.value), v.names);
        const value = output.selector;
        if (value == math.maxInt(usize)) return error.InvalidSelector;
        const id: ?usize = if (value == 0) null else value - 1;
        if (id != try m.decode(code)) return error.InvalidSelector;
        return .{ .source = output.source, .id = id };
    }
};

/// Use the supplied source, which may differ from the actual program.
/// The catalog, graph, hardware and task programs remain fixed.
pub fn run(a: A, h: jobs.Hardware, m: plans.Model, b: Limits) !Report {
    const dims = try h.layout.shape();
    if (m.rails != dims.rails or m.source.len != b.source_length) return error.InvalidShape;
    const source = try controller.sourceImage(m.source, b.source_width);
    var proof = try plans.evaluate(a, m, b.model);
    errdefer proof.deinit();
    if (proof.stats.receipts > b.receipts) return error.ReceiptLimit;
    var manifest = try Advice.init(a, m);
    defer manifest.deinit();
    var template = try side.Template.init(a, m.catalog, b.source_length);
    defer template.deinit();
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    const mem = arena.allocator();
    const n = try m.coordinates();
    const z = try change.zeros(mem, n);
    var remaining = b.assignments;
    if (remaining < n) return error.AssignmentLimit;
    remaining -= n;
    if (try manifest.select(a, m, source, try m.encode(null)) != null) return error.InvalidSelector;
    var stats = Statistics{ .selectors = 1, .self_applied = std.meta.eql(source, controller.image()) };
    const ends = try a.alloc([2]u1, dims.rails);
    defer a.free(ends);
    for (z, 0..) |*x, i| {
        workers.decodeRails(i, ends);
        const k = try workers.identity(a, h, ends, b.workers.kernel);
        if ((k == 1) != controller.diagonal(i, m.rails)) return error.IdentityMismatch;
        try x.add(mem, .{ .m = k, .exp = 0 }, false);
    }
    for (m.settings, 0..) |v, i| {
        if (v.classify(m.rails) != .keep) continue;
        const choice = try manifest.load(a, m, source, try m.encode(i));
        if (choice.id != i) return error.InvalidSelector;
        const copied = try controller.sourceBits(a, choice.source, b.source_width, b.source_length);
        defer a.free(copied);
        stats.selectors += 1;
        var session = try template.start(a, copied, v.key.old);
        defer session.deinit();
        const device = session.device();
        var plan = try workers.Plan.compile(a, h, v.task, device, b.workers);
        defer plan.deinit();
        try plan.verify(a, h, v.task, device, b.workers);
        stats.peak_active = @max(stats.peak_active, plan.assignment.messages.active);
        for (plan.assignment.factors) |x| {
            stats.peak_worker_work = @max(stats.peak_worker_work, x.work);
            stats.peak_description = @max(stats.peak_description, x.description);
        }
        for (proof.index.at(v.key.old)) |pair| {
            var r = try session.issue(a, pair.old, b.workers.trace);
            defer r.deinit();
            try session.verify(a, pair.old, b.workers.trace, r);
            const guesses = try session.guesses(a, pair.old);
            defer a.free(guesses);
            const values = try plan.contract(a, device, guesses, r, &remaining);
            defer a.free(values);
            if (values.len != z.len) return error.InvalidShape;
            for (z, values) |*x, y| try x.add(mem, .{ .m = y, .exp = v.exponent }, false);
            stats.receipts += 1;
        }
    }
    if (stats.selectors != 1 + proof.stats.kept or stats.receipts != proof.stats.receipts) return error.InvalidCount;
    stats.assignments = b.assignments - remaining;
    stats.copied_words = try math.mul(usize, stats.selectors, controller.words);
    const out = Report{ .arena = arena, .comparison = proof, .z = z, .stats = stats };
    try out.identity(a, m.rails);
    return out;
}

/// Substitute the controller's own image only at the final step.
pub fn self(a: A, h: jobs.Hardware, description: plans.Model, b: Limits) !Report {
    const bits = try controller.sourceBits(a, controller.image(), b.source_width, b.source_length);
    defer a.free(bits);
    var m = description;
    m.source = bits;
    return run(a, h, m, b);
}

test "one public term sums distinct old traces with equal pins, plus one identity" {
    const t = std.testing;
    const a = t.allocator;
    const pg = @import("program.zig");
    const selectors = [_]side.Label{ .{ .word = .{ .length = 0, .value = 0 }, .exponent = 1 }, .{ .word = .{ .length = 1, .value = 0 }, .exponent = 1 } };
    const theta = [_]side.Label{.{ .word = .{ .length = 0, .value = 0 }, .exponent = -1 }};
    const catalog = side.Catalog{ .selectors = &selectors, .descriptors = &theta, .width = 1, .pins = &.{ .{ .source = 0 }, .{ .source = 0 } } };
    const graph = pg.Program{ .bits = 3, .pins = &.{ 0, 1, 2 }, .gates = &.{ .equal(0, 1), .sign(2) } };
    const settings = [_]plans.Setting{
        .{ .key = .{ .old = 0, .xi = 77, .tau = 42 }, .exponent = 0, .task = graph },
        .{ .key = .{ .old = 0, .xi = 78, .tau = 42 }, .exponent = 20, .task = graph },
        .{ .key = .{ .old = 0, .xi = 79, .tau = 42 }, .exponent = -32, .task = graph },
    };
    const l = jobs.Layout{ .axes = 1, .p = 1, .intervals = 1, .channels = .{ .factors = 1, .quantum = 1, .lambda = 8, .per_factor = 16 } };
    var h = try jobs.Hardware.init(a, l, .{});
    defer h.deinit();
    const bits = try controller.sourceBits(a, controller.image(), 5, 256);
    defer a.free(bits);
    const model = plans.Model{ .rails = 1, .source = bits, .catalog = catalog, .graph = graph, .settings = &settings };
    var exact = try self(a, h, model, .{});
    defer exact.deinit();
    try exact.verify(a, h, model, .{});
    try t.expect(exact.stats.self_applied);
    try t.expectEqual(2, exact.stats.receipts);
    try t.expectEqual(2, exact.stats.selectors);
    try t.expectEqual(12, exact.stats.assignments);
    try t.expectEqual(-1, exact.z[0].signum());
    var projected = Limits{};
    projected.workers.kernel = .{ .projected = .{} };
    var compact = try self(a, h, model, projected);
    defer compact.deinit();
    try compact.verify(a, h, model, projected);
    for (exact.z, compact.z) |x, y| try t.expect(try x.eql(a, y));
    projected.workers.kernel.projected.bits = 0;
    try t.expectError(error.ProgramTooLong, self(a, h, model, projected));
    const dict = @import("feedback_dictionary.zig");
    var im = try dict.Image.init(a, dict.size);
    defer im.deinit();
    projected.workers.kernel = .{ .dictionary = im.code };
    var shared = try self(a, h, model, projected);
    defer shared.deinit();
    try shared.verify(a, h, model, projected);
    for (exact.z, shared.z) |x, y| try t.expect(try x.eql(a, y));
    im.code[17] ^= 1;
    try t.expectError(error.InvalidDictionary, self(a, h, model, projected));
    bits[0] ^= 1;
    var other = try run(a, h, model, .{});
    defer other.deinit();
    try t.expect(!other.stats.self_applied);
    try t.expectEqual(1, other.z[0].signum());
    try t.expectError(error.ReceiptLimit, run(a, h, model, .{ .receipts = 1 }));
    var names = try Advice.init(a, model);
    defer names.deinit();
    try t.expectError(error.InvalidSelector, names.select(a, model, controller.image(), .{ .length = model.selectorBits(), .value = 1 }));
    exact.z[0].digits.items[0].sign *= -1;
    try t.expectError(error.IdentityMismatch, exact.identity(a, 1));
}
