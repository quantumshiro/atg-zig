//! Automatic finite second compression. Generate all nonzero retained
//! binary settings before reading source values. Each setting is a
//! trivalent program accepted by the existing §15 planner and workers.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const plans = @import("feedback_plan.zig");
const digit = @import("feedback_digit.zig");
const lower = @import("feedback_lower.zig");
const execution = @import("feedback_execution.zig");
const jobs = @import("feedback_jobs.zig");
const side = @import("feedback_side.zig");
const pg = @import("program.zig");

pub const Lowering = enum {
    /// Prefix comparisons and one truth table on up to three pins.
    cover,
    /// One public setting per satisfying word on essential pins.
    words,
    /// One setting per retained column, with internal witness bits.
    tree,
};

pub const Limits = struct {
    input: digit.Limits = .{},
    /// A cover avoids hidden-variable enumeration. A tree can save
    /// public settings at the expense of internal witness bits.
    lowering: Lowering = .cover,
    /// Counts all exponent/shift candidates, including zero columns.
    candidates: usize = 4096,
    /// Total graph entries inspected while constructing digit tables.
    cells: usize = 1 << 20,
    /// Sum of local gate counts over all settings, including duplicates.
    gates: usize = 4096,
    settings: usize = 1024,
};

pub const Stats = struct {
    exponents: usize = 0,
    candidates: usize = 0,
    cells: usize = 0,
    distinct_tables: usize = 0,
    gates: usize = 0,
};

/// Structure shared by all source words. Use Plan.compileFor to
/// prepare a plan without supplying any source bits or public settings.
pub const Problem = struct {
    rails: usize,
    catalog: side.Catalog,
    graph: pg.Program,
};

pub const RunLimits = struct {
    execution: execution.Limits = .{},
    pins: usize = 4096,
};

/// Counts for one execution, including the identity branch. A checked
/// run also repeats the execution for verification.
pub const Estimate = struct {
    layout: jobs.Layout,
    receipts: usize,
    assignments: u128,
    peak_active: usize,

    pub fn check(e: Estimate, b: RunLimits) !void {
        if (e.layout.channels.per_factor > b.pins) return error.PinBudgetExceeded;
        if (e.receipts > b.execution.receipts) return error.ReceiptLimit;
        if (e.assignments > b.execution.assignments) return error.AssignmentLimit;
    }
};

pub const Run = struct {
    layout: jobs.Layout,
    result: execution.Report,

    pub fn deinit(r: *Run) void {
        r.result.deinit();
        r.* = undefined;
    }
};

/// An owned graph, catalog and generated plans. The caller retains the
/// source words. Replace only their values after compilation.
pub const Plan = struct {
    arena: std.heap.ArenaAllocator,
    rails: usize,
    catalog: side.Catalog,
    graph: pg.Program,
    settings: []const plans.Setting,
    source_length: usize,
    stats: Stats,

    pub fn deinit(self: *Plan) void {
        self.arena.deinit();
        self.* = undefined;
    }

    pub fn model(self: Plan, source: []const u1) !plans.Model {
        if (source.len != self.source_length) return error.InvalidSource;
        return .{ .rails = self.rails, .catalog = self.catalog, .graph = self.graph, .settings = self.settings, .source = source };
    }

    pub fn evaluate(self: Plan, a: A, source: []const u1, b: plans.Limits) !plans.Result {
        return plans.evaluate(a, try self.model(source), b);
    }

    /// Use one factor and one rail per axis. Message capacity is a
    /// positive power of two. This baseline favors small instances.
    pub fn hardware(self: Plan, a: A, capacity: usize) !jobs.Hardware {
        if (capacity == 0 or !math.isPowerOfTwo(capacity)) return error.InvalidDimension;
        const tape = try math.mul(usize, capacity, 2);
        return jobs.Hardware.init(a, .{ .axes = self.rails, .p = 1, .intervals = 1, .channels = .{ .factors = 1, .quantum = 1, .lambda = capacity, .per_factor = tape } }, .{});
    }

    /// Run the generated settings with the controller's own image.
    pub fn selfApply(self: Plan, a: A, capacity: usize, b: execution.Limits) !execution.Report {
        if (self.source_length != b.source_length) return error.InvalidSource;
        var hw = try self.hardware(a, capacity);
        defer hw.deinit();
        const description = plans.Model{ .rails = self.rails, .catalog = self.catalog, .graph = self.graph, .settings = self.settings, .source = &.{} };
        return execution.self(a, hw, description, b);
    }

    /// Count messages from the worker schema before constructing any
    /// route. With one factor there are no inter-factor rail moves and
    /// quantum one leaves each link unpadded.
    pub fn estimate(self: Plan, a: A, b: execution.Limits) !Estimate {
        if (self.source_length != b.source_length) return error.InvalidSource;
        const base = jobs.Layout{ .axes = self.rails, .p = 1, .intervals = 1, .channels = .{ .factors = 1, .quantum = 1, .lambda = 1, .per_factor = 2 } };
        var template = try side.Template.init(a, self.catalog, self.source_length);
        defer template.deinit();
        const source = try a.alloc(u1, self.source_length);
        defer a.free(source);
        @memset(source, 0);
        const input = try self.model(source);
        const index = try plans.Index.build(a, input);
        defer a.free(index.pairs);
        const n = try input.coordinates();
        var assignments: u128 = n;
        var receipts: usize = 0;
        var peak: usize = 0;
        for (self.settings) |s| {
            var session = try template.start(a, source, s.key.old);
            defer session.deinit();
            var schema = try @import("feedback_schema.zig").Schema.init(a, base, s.task, session.device(), b.workers.trace);
            defer schema.deinit();
            var raw: usize = 0;
            for (schema.messages) |msg| raw = try math.add(usize, raw, msg.bits);
            peak = @max(peak, raw);
            const pairs = index.at(s.key.old).len;
            receipts = try math.add(usize, receipts, pairs);
            if (schema.hidden >= 127) return error.AssignmentLimit;
            const count = @as(u128, 1) << @intCast(schema.hidden);
            const visits = try math.mul(u128, try math.mul(u128, n, pairs), count);
            assignments = try math.add(u128, assignments, visits);
        }
        const strict = b.workers.jobs.strict;
        const need = try math.mul(usize, @max(1, peak), if (strict) 64 else 1);
        const lambda = try math.ceilPowerOfTwo(usize, need);
        var l = base;
        l.channels.lambda = lambda;
        l.channels.per_factor = try math.mul(usize, lambda, if (strict) 16 else 2);
        return .{ .layout = l, .receipts = receipts, .assignments = assignments, .peak_active = peak };
    }

    pub fn layout(self: Plan, a: A, b: execution.Limits) !jobs.Layout {
        return (try self.estimate(a, b)).layout;
    }

    /// Allocate the physical board, run self-application, then rebuild
    /// the result from the public graph and independently replay the RAM.
    pub fn checked(self: Plan, a: A, limits: RunLimits) !Run {
        const b = limits.execution;
        const estimate_result = try self.estimate(a, b);
        try estimate_result.check(limits);
        const l = estimate_result.layout;
        var h = try jobs.Hardware.init(a, l, .{});
        defer h.deinit();
        const controller = @import("controller.zig");
        const bits = try controller.sourceBits(a, controller.image(), b.source_width, b.source_length);
        defer a.free(bits);
        const input = try self.model(bits);
        var r = try execution.self(a, h, input, b);
        errdefer r.deinit();
        if (!r.stats.self_applied) return error.IdentityMismatch;
        if (r.stats.assignments != estimate_result.assignments or r.stats.receipts != estimate_result.receipts or
            r.stats.peak_active != estimate_result.peak_active) return error.InvalidCount;
        try r.verify(a, h, input, b);
        return .{ .layout = l, .result = r };
    }

    /// The plan owns its copy of the problem. Source length defaults
    /// to the size used by checked() when passed default limits.
    pub fn compileFor(a: A, problem: Problem, limits: Limits) !Plan {
        const length = (execution.Limits{}).source_length;
        return compile(a, .{
            .rails = problem.rails,
            .catalog = problem.catalog,
            .graph = problem.graph,
            .settings = &.{},
            .source = &(@as([length]u1, @splat(0))),
        }, limits);
    }

    /// The input must have no pre-existing settings. Supply the source
    /// length using the input slice. Its contents never select a task.
    pub fn compile(a: A, input: plans.Model, limits: Limits) !Plan {
        if (input.settings.len != 0) return error.ExistingSettings;
        const cat = input.catalog;
        const pairs = try math.mul(usize, cat.selectors.len, cat.descriptors.len);
        if (pairs > limits.input.report.pairs) return error.PairLimit;
        try input.check(a, limits.input.model);
        try input.graph.validate(a);
        const size = @as(usize, 1) << @intCast(input.graph.pins.len);
        if (size > limits.input.graph_entries) return error.GraphLimit;
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        const mem = arena.allocator();
        const exponents = try a.alloc(i64, pairs);
        defer a.free(exponents);
        for (cat.selectors, 0..) |s, i| for (cat.descriptors, 0..) |d, j| {
            exponents[i * cat.descriptors.len + j] = try math.add(i64, s.exponent, d.exponent);
        };
        std.mem.sort(i64, exponents, {}, std.sort.asc(i64));
        const E: i64 = @intCast(input.rails);
        const low = -30 * E;
        const high = 20 * E;
        var stats = Stats{};
        var table_cache: std.StringHashMapUnmanaged([]const pg.Program) = .empty;
        defer {
            var it = table_cache.keyIterator();
            while (it.next()) |key| a.free(key.*);
            table_cache.deinit(a);
        }
        const packed_row = try a.alloc(u8, (size + 7) / 8);
        defer a.free(packed_row);
        var setting_list: std.ArrayList(plans.Setting) = .empty;
        defer setting_list.deinit(a);
        var graph = try input.graph.contractWide(a, false, limits.input.model.operations);
        defer graph.deinit();
        const row = try a.alloc(u1, size);
        defer a.free(row);
        for (exponents, 0..) |old, i| {
            if (i > 0 and old == exponents[i - 1]) continue;
            stats.exponents += 1;
            // Negative bit positions vanish for every integral graph entry.
            var shift = @max(low, old);
            while (shift < high) : (shift += 1) {
                if (stats.candidates >= limits.candidates) return error.CandidateLimit;
                stats.candidates += 1;
                if (size > limits.cells - stats.cells) return error.CellLimit;
                stats.cells += size;
                for (graph.data, row) |v, *dest| dest.* = try digit.coefficient(v, old, shift);
                if (std.mem.indexOfScalar(u1, row, 1) == null) continue;
                if (setting_list.items.len >= limits.settings) return error.SettingLimit;
                @memset(packed_row, 0);
                for (row, 0..) |v, k| packed_row[k / 8] |= @as(u8, v) << @truncate(k);
                const tasks = table_cache.get(packed_row) orelse blk: {
                    const truth = @import("feedback_report.zig").Truth{ .rails = input.graph.pins.len, .values = row };
                    const programs = switch (limits.lowering) {
                        .cover => try lower.cover(a, mem, truth, limits.settings - setting_list.items.len, limits.gates - stats.gates),
                        .words => try lower.words(a, mem, truth, limits.settings - setting_list.items.len, limits.gates - stats.gates),
                        .tree => tree: {
                            const single = try mem.alloc(pg.Program, 1);
                            single[0] = try lower.build(a, mem, truth, limits.input.report, limits.gates - stats.gates);
                            break :tree single;
                        },
                    };
                    const key = try a.dupe(u8, packed_row);
                    errdefer a.free(key);
                    try table_cache.putNoClobber(a, key, programs);
                    stats.distinct_tables += 1;
                    break :blk programs;
                };
                if (tasks.len > limits.settings - setting_list.items.len) return error.SettingLimit;
                for (tasks, 0..) |task, id| {
                    if (task.gates.len > limits.gates - stats.gates) return error.GateLimit;
                    stats.gates += task.gates.len;
                    try setting_list.append(a, .{ .key = .{ .old = old, .xi = id, .tau = @intCast(shift - low) }, .exponent = shift, .task = task });
                }
            }
        }
        const settings = try mem.dupe(plans.Setting, setting_list.items);
        const owned = Plan{ .rails = input.rails, .catalog = .{
            .selectors = try mem.dupe(side.Label, cat.selectors),
            .descriptors = try mem.dupe(side.Label, cat.descriptors),
            .width = cat.width,
            .pins = try mem.dupe(side.Pin, cat.pins),
        }, .graph = .{ .bits = input.graph.bits, .pins = try mem.dupe(usize, input.graph.pins), .gates = try mem.dupe(pg.Gate, input.graph.gates) }, .source_length = input.source.len, .stats = stats, .settings = settings, .arena = arena };
        try (try owned.model(input.source)).check(a, limits.input.model);
        return owned;
    }
};

fn fixture() plans.Model {
    return .{ .rails = 1, .source = &.{0}, .catalog = .{
        .selectors = &.{ .{ .word = .{ .length = 1, .value = 0 }, .exponent = 0 }, .{ .word = .{ .length = 1, .value = 1 }, .exponent = 0 } },
        .descriptors = &.{.{ .word = .{ .length = 0, .value = 0 }, .exponent = 0 }},
        .width = 1,
        .pins = &.{ .{ .source = 0 }, .{ .source = 0 } },
    }, .graph = .{ .bits = 3, .pins = &.{ 0, 1, 2 }, .gates = &.{ .equal(0, 1), .sign(2) } }, .settings = &.{} };
}

test "automatic settings preserve repeated old pairs and signed high multiples" {
    const t = std.testing;
    const a = t.allocator;
    const input = comptime fixture();
    var p = try Plan.compile(a, input, .{});
    defer p.deinit();
    try t.expectEqual(1, p.stats.exponents);
    try t.expectEqual(20, p.settings.len);
    try t.expectEqual(2, p.stats.distinct_tables);
    for ([_]u1{ 0, 1 }) |source| {
        var r = try p.evaluate(a, &.{source}, .{});
        defer r.deinit();
        try r.verify(a, try p.model(&.{source}), .{});
        try t.expectEqual(40, r.stats.receipts);
        try t.expectEqual(if (source == 1) @as(i8, -1) else 1, r.zhat[0].signum());
        try t.expectEqual(@as(i8, 1), r.reduced[0].signum());
        try t.expectEqual(source == 1, r.high[0].signum() != 0);
        try t.expectEqual(0, r.low[0].signum());
    }
    try t.expectError(error.InvalidSource, p.model(&.{}));
    try t.expectError(error.ExistingSettings, Plan.compile(a, try p.model(input.source), .{}));
    try t.expectError(error.CellLimit, Plan.compile(a, input, .{ .cells = 7 }));
    try t.expectError(error.CandidateLimit, Plan.compile(a, input, .{ .candidates = 19 }));
    try t.expectError(error.SettingLimit, Plan.compile(a, input, .{ .settings = 19 }));
    try t.expectError(error.GateLimit, Plan.compile(a, input, .{ .gates = 19 }));
}

test "automatic settings run a real retained term with the controller's own source" {
    const t = std.testing;
    const a = t.allocator;
    var input = comptime fixture();
    input.graph.gates = &.{ .equal(0, 1), .pin(2, 0) };
    input.source = &(@as([256]u1, @splat(0)));
    var p = try Plan.compile(a, input, .{});
    defer p.deinit();
    try t.expectEqual(1, p.settings.len);
    var result = try p.selfApply(a, 8, .{});
    defer result.deinit();
    try t.expect(result.stats.self_applied);
    try t.expectEqual(2, result.stats.selectors);
    try t.expectEqual(2, result.stats.receipts);
    try result.identity(a, 1);
}

test "automatic settings synthesize a board and replay a graph with four dependent pins" {
    const t = std.testing;
    const a = t.allocator;
    const input = plans.Model{ .rails = 1, .source = &(@as([256]u1, @splat(0))), .catalog = .{
        .selectors = &.{.{ .word = .{ .length = 0, .value = 0 }, .exponent = 0 }},
        .descriptors = &.{.{ .word = .{ .length = 0, .value = 0 }, .exponent = 0 }},
        .width = 2,
        .pins = &.{ .{ .source = 0 }, .{ .source = 1 } },
    }, .graph = .{ .bits = 4, .pins = &.{ 0, 1, 2, 3 }, .gates = &.{ .equal(0, 2), .equal(1, 3) } }, .settings = &.{} };
    var p = try Plan.compile(a, input, .{});
    defer p.deinit();
    try t.expectEqual(2, p.settings.len);
    const estimate_result = try p.estimate(a, .{});
    try t.expectEqual(6, estimate_result.peak_active);
    try t.expectEqual(2, estimate_result.receipts);
    try t.expectEqual(12, estimate_result.assignments);
    try t.expectError(error.InvalidDimension, p.hardware(a, 0));
    try t.expectError(error.InvalidDimension, p.hardware(a, 3));
    var strict = execution.Limits{};
    strict.workers.jobs.strict = true;
    const budget = try p.layout(a, strict);
    try t.expectEqual(16 * budget.channels.lambda, budget.channels.per_factor);
    try t.expectError(error.AssignmentLimit, p.checked(a, .{ .execution = .{ .assignments = 3 } }));
    try t.expectError(error.ReceiptLimit, p.checked(a, .{ .execution = .{ .receipts = 1 } }));
    try t.expectError(error.PinBudgetExceeded, p.checked(a, .{ .pins = 1 }));
    var res = try p.checked(a, .{});
    defer res.deinit();
    try t.expectEqual(3, res.result.stats.selectors);
    try t.expectEqual(2, res.result.stats.receipts);
    try t.expect(res.result.stats.self_applied);
    try t.expect(budget.channels.lambda >= 64 * res.result.stats.peak_active);
    try t.expect(res.layout.channels.lambda >= res.result.stats.peak_active);
    var tree = try Plan.compile(a, input, .{ .lowering = .tree });
    defer tree.deinit();
    try t.expectEqual(1, tree.settings.len);
    var r = try tree.evaluate(a, input.source, .{});
    defer r.deinit();
    var cover = try p.evaluate(a, input.source, .{});
    defer cover.deinit();
    for (r.reduced, cover.reduced) |x, y| try t.expect(try x.eql(a, y));
}

test "automatic settings keep the lower endpoint and verify both discarded tails" {
    const t = std.testing;
    const a = t.allocator;
    const problem = Problem{ .rails = 1, .catalog = .{
        .selectors = &.{
            .{ .word = .{ .length = 2, .value = 0 }, .exponent = -31 },
            .{ .word = .{ .length = 2, .value = 1 }, .exponent = -30 },
            .{ .word = .{ .length = 2, .value = 2 }, .exponent = 20 },
        },
        .descriptors = &.{.{ .word = .{ .length = 0, .value = 0 }, .exponent = 0 }},
        .width = 0,
        .pins = &.{},
    }, .graph = .{ .bits = 2, .pins = &.{ 0, 1 }, .gates = &.{.equal(0, 1)} } };
    var p = try Plan.compileFor(a, problem, .{});
    defer p.deinit();
    try t.expectEqual(3, p.stats.exponents);
    try t.expectEqual(1, p.settings.len);
    try t.expectEqual(-30, p.settings[0].exponent);
    const source = [_]u1{0} ** 256;
    var result = try p.evaluate(a, &source, .{});
    defer result.deinit();
    try result.verify(a, try p.model(&source), .{});
    try t.expectEqual(-31, result.low[0].valuation().?);
    try t.expectEqual(20, result.high[0].valuation().?);
    try t.expectEqual(-30, result.reduced[0].valuation().?);
}

fn checkAllocations(a: A) !void {
    var input = comptime fixture();
    input.graph.gates = &.{ .equal(0, 1), .pin(2, 1) };
    var p = try Plan.compile(a, input, .{});
    defer p.deinit();
}

test "automatic settings release temporary tables on allocation failures" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, checkAllocations, .{});
}
