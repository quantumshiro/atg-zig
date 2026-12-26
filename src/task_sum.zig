//! Evaluate the exterior sum of products of graph blocks in Lemma 10.1.
//! Each input row names one entry from each block. Repeated summands
//! are counted with multiplicity even if they cancel in the signed sum.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const tasks = @import("tasks.zig");
const tree = tasks.tree;
const program = @import("program.zig");
const rounds = @import("rounds.zig");
const wide = @import("wide.zig");
const halving = @import("halving.zig");
const Tensor = wide.Tensor;
const Sum = wide.Sum;
const t = std.testing;

fn mul(x: usize, y: usize) !usize {
    return math.mul(usize, x, y);
}
fn plus(x: usize, y: usize) !usize {
    return math.add(usize, x, y);
}

pub const Group = struct {
    legs: usize,
    intervals: usize,
};

pub const Spec = struct {
    /// Declared S_i and the original interval layout in logical pin order.
    size: u128,
    bases: []const Group,
    /// When present all leaves are uniform and the work bound uses
    /// (1+log₂ h)^degree times F_i+W_i+S_i h^(-.04).
    uniform_degree: ?u8 = null,

    pub fn pins(spec: Spec, q: usize) !usize {
        if (spec.size == 0 or !math.isPowerOfTwo(q)) return error.InvalidScale;
        var n: usize = 0;
        for (spec.bases) |b| {
            if (b.legs == 0 or b.legs > 4 or !math.isPowerOfTwo(b.intervals)) return error.InvalidBase;
            n = try plus(n, try mul(b.legs, b.intervals));
        }
        n = try mul(n, q);
        if (n > 4 * @as(u256, spec.size)) return error.TooManyPins;
        if (n >= @bitSizeOf(usize)) return error.OutputTooLarge;
        return n;
    }
};

pub const Pick = struct {
    output: usize,
    entries: []const usize,
    negative: bool = false,
};

pub const Exterior = struct {
    exponent: i64,
    sources: []const program.Program,
    linear: []const Pick,
};

pub const Role = enum { active, cut, metadata };
pub const Block = struct {
    layout: tasks.Layout,
    /// Re-prepare the source trees. The compiled metadata is never trusted.
    recipes: []const tree.Prepared,
    /// Logical pin to physical input offset. Null means identity.
    external: ?[]const usize = null,
    /// Without a map, padded messages are cuts and other messages are active.
    roles: ?[]const Role = null,
    pub fn replicas(c: tasks.replicas.Compiled) Block {
        return .{ .layout = c.layout, .recipes = c.recipes, .external = c.external };
    }
    pub fn grouped(c: tasks.grouped.Compiled) Block {
        return .{ .layout = c.layout, .recipes = c.plan.recipes };
    }

    fn placement(b: Block, spec: Spec, q: usize, n: usize) !void {
        if (n != try spec.pins(q) or b.layout.q != q) return error.PinMismatch;
        if (b.external) |v| try @import("layout.zig").permutation(n, v);
        var owner: [@bitSizeOf(usize)]usize = undefined;
        var index: usize = 0;
        for (b.layout.bases) |base| for (0..base.legs) |_| for (base.owners) |task| {
            owner[index] = task;
            index += 1;
        };
        if (index != n / q) return error.PinMismatch;
        index = 0;
        for (spec.bases) |base| {
            for (0..base.intervals) |i| {
                var target: ?usize = null;
                for (0..base.legs) |j| {
                    const start = index + (j * base.intervals + i) * q;
                    const dest = if (b.external) |v| v[start] / q else start / q;
                    if (b.external) |v| for (v[start..][0..q]) |bit| {
                        if (bit / q != dest) return error.SplitInterval;
                    };
                    if (target) |id| if (id != owner[dest]) return error.SplitBase;
                    target = owner[dest];
                }
            }
            index += base.legs * base.intervals * q;
        }
    }
    fn traffic(b: Block, spec: Spec, log_h: u6, report: tasks.Report) !rounds.Block {
        if (b.roles) |r| if (r.len != b.layout.messages.len) return error.InvalidRole;
        var out = rounds.Block{ .size = spec.size, .active = 0, .cuts = 0, .records = 0 };
        for (b.layout.messages, 0..) |m, i| {
            const role: Role = if (b.roles) |r| r[i] else if (m.padding != null) .cut else .active;
            if (role == .active and m.padding != null) return error.InvalidRole;
            for (m.widths) |w| {
                const n = m.padding orelse w;
                switch (role) {
                    .active => out.active += n,
                    .cut => out.cuts += n,
                    .metadata => out.records += n,
                }
            }
        }
        if (try out.length() != report.traffic) return error.TrafficMismatch;
        if (spec.uniform_degree) |degree| {
            const factor = math.powi(u128, 1 + @as(u128, log_h), degree) catch return error.Overflow;
            const overhead = (try math.divCeil(u128, report.work, factor)) -| (report.open + report.traffic);
            if (!rounds.Exponent.uniform_work.saves(log_h, overhead, spec.size)) return error.UniformWork;
        }
        return out;
    }

    fn permute(b: Block, x: usize) usize {
        const p = b.external orelse return x;
        var y: usize = 0;
        for (p, 0..) |dest, i| {
            const bit = (x >> @intCast(p.len - 1 - i)) & 1;
            y |= bit << @intCast(p.len - 1 - dest);
        }
        return y;
    }
};

pub const Setting = struct { eta: usize, exponent: i64, blocks: []const Block };
pub const Limits = struct {
    log_h: u6,
    q: usize,
    final: halving.Reference,
    /// Extra binary digits allowed beyond floor(X*) in the path bound.
    extra: u64,
    tasks: tasks.replicas.Budget,
    /// Scalar elimination, key scans, and exterior product operations.
    operations: u128,
};

pub const Problem = struct {
    output_bits: usize,
    specs: []const Spec,
    exterior: []const Exterior,
    settings: []const Setting,
    limits: Limits,

    pub fn validate(p: Problem) !u128 {
        const l = p.limits;
        if (p.specs.len == 0 or !math.isPowerOfTwo(l.q)) return error.InvalidShape;
        if (p.output_bits >= @bitSizeOf(usize) or (@as(u128, 1) << @intCast(p.output_bits)) > l.operations) return error.OperationBudgetExceeded;
        const count = @as(usize, 1) << @intCast(p.output_bits);
        const h = @as(u128, 1) << l.log_h;
        var size: u128 = 0;
        for (p.specs) |spec| {
            _ = try spec.pins(l.q);
            size = try math.add(u128, size, spec.size);
        }
        for (p.exterior) |e| {
            if (e.sources.len != p.specs.len) return error.InvalidShape;
            if (h < 16 and @abs(e.exponent) > (@as(u64, 1) << @intCast(4 * h))) return error.ExteriorExponent;
            for (e.sources, p.specs) |src, spec| if (src.pins.len != try spec.pins(l.q)) return error.PinMismatch;
            for (e.linear) |r| {
                if (r.output >= count or r.entries.len != e.sources.len) return error.InvalidSelection;
                for (r.entries, e.sources) |idx, src| if (idx >= @as(usize, 1) << @intCast(src.pins.len)) return error.InvalidSelection;
            }
        }
        for (p.settings) |s| {
            if (s.eta >= p.exterior.len or s.blocks.len != p.specs.len) return error.InvalidSetting;
            if (@abs(s.exponent) > @as(u256, size) * h) return error.Exponent;
        }
        return size;
    }
};

/// One dictionary for every setting, including repeated logical blocks.
/// Borrow the original trees and layouts throughout the evaluation.
pub const Bank = struct {
    allocator: A,
    width: usize,
    recipes: []tree.Prepared,
    plans: []tasks.Plan,
    dictionary: tree.Dictionary,
    traffic: []rounds.Totals,

    pub fn deinit(b: *Bank) void {
        b.dictionary.deinit();
        b.allocator.free(b.traffic);
        for (b.plans) |*plan| plan.deinit();
        b.allocator.free(b.plans);
        for (b.recipes) |*r| r.deinit();
        b.allocator.free(b.recipes);
        b.* = undefined;
    }
    pub fn at(b: Bank, i: usize) ![]const tasks.Plan {
        if (i >= b.traffic.len) return error.InvalidIndex;
        return b.plans[i * b.width ..][0..b.width];
    }

    pub fn compile(a: A, p: Problem) !Bank {
        _ = try p.validate();
        const l = p.limits;
        const n = try mul(p.settings.len, p.specs.len);
        if (n > l.operations) return error.OperationBudgetExceeded;
        var nr: usize = 0;
        for (p.settings) |s| for (s.blocks) |b| {
            nr = try plus(nr, b.recipes.len);
            if (nr > l.tasks.advice.rows) return error.DictionaryTooLarge;
        };
        const recipes = try a.alloc(tree.Prepared, nr);
        var ready: usize = 0;
        errdefer {
            for (recipes[0..ready]) |*r| r.deinit();
            a.free(recipes);
        }
        const plans = try a.alloc(tasks.Plan, n);
        var issued: usize = 0;
        errdefer {
            for (plans[0..issued]) |*x| x.deinit();
            a.free(plans);
        }
        const totals = try a.alloc(rounds.Totals, p.settings.len);
        errdefer a.free(totals);
        const bits = try a.alloc(rounds.Block, p.specs.len);
        defer a.free(bits);
        for (p.settings, totals) |s, *report| {
            for (s.blocks, p.specs, bits) |b, spec, *charge| {
                const first = ready;
                for (b.recipes) |src| {
                    if (spec.uniform_degree != null) for (src.tree.nodes) |item| switch (item.body) {
                        .join => {},
                        .leaf => |leaf| if (!leaf.uniform) return error.VaryingTable,
                    };
                    recipes[ready] = try src.tree.prepare(a, l.tasks.lookup);
                    ready += 1;
                    if (!rounds.Exponent.dictionary.fits(l.log_h, recipes[ready - 1].keyBits(), 1)) return error.KeyTooLong;
                }
                const q = &plans[issued];
                q.* = try tasks.Plan.issue(a, b.layout, recipes[first..ready], l.tasks.plan);
                issued += 1;
                try b.placement(spec, l.q, q.report.open);
                charge.* = try b.traffic(spec, l.log_h, q.report);
            }
            report.* = try rounds.communication(l.log_h, l.final, bits);
        }
        const dict = try tree.Dictionary.compile(a, recipes, l.tasks.advice);
        return .{ .allocator = a, .width = p.specs.len, .recipes = recipes, .plans = plans, .dictionary = dict, .traffic = totals };
    }
};

pub fn blank(a: A, output_bits: usize) !Tensor {
    if (output_bits >= @bitSizeOf(usize)) return error.OutputTooLarge;
    var dims: [@bitSizeOf(usize)]usize = undefined;
    @memset(dims[0..output_bits], 2);
    return Tensor.init(a, dims[0..output_bits]);
}

fn pay(left: *u128, cost: u128) !void {
    if (cost > left.*) return error.OperationBudgetExceeded;
    left.* -= cost;
}

fn combine(a: A, dst: Tensor, tables: []const Tensor, blocks: ?[]const Block, terms: []const Pick, exponent: i64, unsigned: bool, left: *u128) !void {
    for (terms) |row| {
        try pay(left, @as(u128, tables.len) + 1);
        var item = try Sum.fromInt(a, @as(i8, 1));
        defer item.deinit(a);
        for (row.entries, tables, 0..) |index, table, j| {
            const i = if (blocks) |bs| bs[j].permute(index) else index;
            if (i >= table.data.len) return error.InvalidSelection;
            const next = try item.mul(a, table.data[i]);
            item.deinit(a);
            item = next;
        }
        if (unsigned) try dst.data[row.output].append(a, item, false) else try dst.data[row.output].appendShifted(a, item, exponent, row.negative);
    }
}

fn source(a: A, dst: Tensor, e: Exterior, left: *u128) !void {
    const terms = try a.alloc(Tensor, e.sources.len);
    defer a.free(terms);
    var done: usize = 0;
    defer for (terms[0..done]) |*x| x.deinit();
    for (terms, e.sources) |*term, original| {
        term.* = try original.contractWideBudget(a, false, left);
        done += 1;
    }
    try combine(a, dst, terms, null, e.linear, e.exponent, false, left);
}

fn evaluateSetting(a: A, dst: Tensor, p: Problem, bank: Bank, i: usize, unsigned: bool, left: *u128) !void {
    const plans = try bank.at(i);
    const s = p.settings[i];
    const terms = try a.alloc(Tensor, plans.len);
    defer a.free(terms);
    var done: usize = 0;
    defer for (terms[0..done]) |*x| x.deinit();
    for (terms, plans) |*term, plan| {
        term.* = try plan.contractWideBudget(a, bank.dictionary, unsigned, left);
        done += 1;
    }
    try combine(a, dst, terms, s.blocks, p.exterior[s.eta].linear, s.exponent, unsigned, left);
}

pub const Result = struct {
    original: Tensor,
    retained: Tensor,
    paths: Tensor,
    operations: u128,
    peak_messages: u128,
    dictionary_rows: usize,
    distinct_rows: usize,
    max_key: usize,

    pub fn deinit(r: *Result) void {
        r.original.deinit();
        r.retained.deinit();
        r.paths.deinit();
        r.* = undefined;
    }
};

/// Evaluate both complete expressions. Count accepting paths before
/// cancellation with no powers of two attached to the count.
pub fn evaluate(a: A, p: Problem) !Result {
    var bank = try Bank.compile(a, p);
    defer bank.deinit();
    var original = try blank(a, p.output_bits);
    errdefer original.deinit();
    var retained = try blank(a, p.output_bits);
    errdefer retained.deinit();
    var paths = try blank(a, p.output_bits);
    errdefer paths.deinit();
    var left = p.limits.operations;
    for (p.exterior) |e| try source(a, original, e, &left);
    var peak: u128 = 0;
    for (bank.traffic, 0..) |entry, i| {
        peak = @max(peak, entry.messages);
        try evaluateSetting(a, retained, p, bank, i, false, &left);
        try evaluateSetting(a, paths, p, bank, i, true, &left);
    }
    const x = p.limits.final;
    const live = if (x.shift >= 128) 0 else x.numerator >> @intCast(x.shift);
    const bits = @as(u256, live) + p.limits.extra;
    if (bits <= math.maxInt(i64)) {
        for (paths.data) |count| if (!try count.atMostPower(a, @intCast(bits))) return error.PathBudgetExceeded;
    }
    return .{ .original = original, .retained = retained, .paths = paths, .operations = p.limits.operations - left, .peak_messages = peak, .dictionary_rows = bank.dictionary.rows, .distinct_rows = bank.dictionary.unique, .max_key = bank.dictionary.max_bits };
}

const budget = tasks.replicas.Budget{
    .plan = .{ .records = 8192, .open_bits = 512, .message_bits = 4096, .task_ports = 64, .task_work = 4096, .block_work = 50000, .key_bits = 1024 },
    .lookup = .{ .key_bits = 1024, .scratch_bits = 128, .operations = 4096 },
    .advice = .{ .rows = 4096, .vertices = 65536, .operations = 1_000_000 },
};

test "external signs, two nontrivial permutations and no cancellation of path counts" {
    const a = t.allocator;
    const base = program.Program{ .bits = 3, .pins = &.{ 2, 0 }, .gates = &.{ program.Gate.equal(0, 1), program.Gate.equal(1, 2) } };
    const req = tasks.replicas.Request{ .program = base, .copies = 4, .interval = 2, .shifts = &.{ 0, 3, 0 } };
    var replica = try base.replicate(a, 4, req.shifts);
    defer replica.deinit();
    var c = try tasks.replicas.compile(a, req, budget);
    defer c.deinit();
    const spec = Spec{ .size = 512, .bases = &.{ .{ .legs = 1, .intervals = 2 }, .{ .legs = 1, .intervals = 2 } }, .uniform_degree = 2 };
    const picks = [_]Pick{
        .{ .output = 0, .entries = &.{ 0x18, 0x24 } },
        .{ .output = 0, .entries = &.{ 0x18, 0x24 }, .negative = true },
        .{ .output = 1, .entries = &.{ 0x18, 0x42 }, .negative = true },
        .{ .output = 1, .entries = &.{ 0x11, 0x42 } },
    };
    var blocks = [_]Block{ Block.replicas(c), Block.replicas(c) };
    const ex = Exterior{ .sources = &.{ replica.program, replica.program }, .linear = &picks, .exponent = 7 };
    const setting = Setting{ .eta = 0, .exponent = 7, .blocks = &blocks };
    var p = Problem{ .specs = &.{ spec, spec }, .output_bits = 1, .exterior = &.{ex}, .settings = &.{setting}, .limits = .{ .log_h = 10, .q = 2, .final = .{ .numerator = 8 }, .extra = 0, .operations = 2_000_000, .tasks = budget } };
    var out = try evaluate(a, p);
    defer out.deinit();
    try t.expect(try out.original.eql(out.retained));
    try t.expectEqual(0, out.retained.data[0].signum());
    try t.expectEqual(1, out.paths.data[0].logFloor().?);
    try t.expectEqual(-1, out.retained.data[1].signum());
    try t.expectEqual(7, out.retained.data[1].logFloor().?);
    try t.expectEqual(0, out.paths.data[1].logFloor().?);
    try t.expectEqual(8, out.peak_messages);
    try t.expect(out.distinct_rows < out.dictionary_rows);
    p.limits.final.numerator = 7;
    try t.expectError(error.Active, evaluate(a, p));
    p.limits.final.numerator = 8;
    p.limits.operations = out.operations - 1;
    try t.expectError(error.OperationBudgetExceeded, evaluate(a, p));
    p.limits.operations = out.operations;
    blocks[0].external = &.{ 1, 2, 0, 3, 4, 5, 6, 7 };
    try t.expectError(error.SplitInterval, evaluate(a, p));
}

pub const substitution = @import("substitution.zig").wide;
pub const Phase = struct {
    parameters: substitution.Parameters,
    terms: []const substitution.Term,
    max_states: usize = 65536,
};

pub const Accuracy = struct {
    /// z, measured in binary digits. Each transition requests 2z.
    z: u64,
    /// Integer upper factor for z ≤ c_z X*.
    factor: u64,
    phases: []const Phase,

    fn validate(r: Accuracy, l: Limits) !void {
        if (r.z < (@as(u64, 1) << l.log_h) or r.z > math.maxInt(i64) / 2) return error.InvalidPrecision;
        if ((@as(u384, r.z) << l.final.shift) > @as(u384, r.factor) * l.final.numerator) return error.InvalidPrecision;
        if (r.z < @bitSizeOf(usize) and r.phases.len > (@as(usize, 1) << @intCast(r.z))) return error.TooManyPhases;
        for (r.phases) |phase| if (phase.parameters.level != 2 * r.z) return error.PhasePrecision;
    }
};

pub const Certificate = struct {
    result: Result,
    high: Tensor,
    low: Tensor,
    phase_operations: u128,
    peak_states: usize,

    pub fn deinit(c: *Certificate) void {
        c.result.deinit();
        c.high.deinit();
        c.low.deinit();
        c.* = undefined;
    }
    pub fn check(c: Certificate, a: A, z: u64) !void {
        const level = math.cast(i64, z) orelse return error.InvalidPrecision;
        if (level == 0) return error.InvalidPrecision;
        const r = c.result;
        try r.original.validate();
        for ([_]Tensor{ r.retained, c.high, c.low }) |x| {
            try x.validate();
            if (!std.mem.eql(usize, r.original.dims, x.dims)) return error.InvalidShape;
        }
        for (r.original.data, r.retained.data, c.high.data, c.low.data) |x, y, h, l| {
            if (!h.divisible(level) or !try l.small(a, level)) return error.Inaccurate;
            var residual = try x.clone(a);
            defer residual.deinit(a);
            try residual.append(a, y, true);
            try residual.append(a, h, true);
            try residual.append(a, l, true);
            if (residual.signum() != 0) return error.IncorrectIdentity;
        }
    }
};

/// Verify each complete pre-substitution expression before accepting
/// the retained value as the next expression. The terminal tensor must
/// be the actual signed task sum, even for zero-step certificates.
pub fn verify(a: A, p: Problem, r: Accuracy) !Certificate {
    try r.validate(p.limits);
    var result = try evaluate(a, p);
    errdefer result.deinit();
    var high = try blank(a, p.output_bits);
    errdefer high.deinit();
    var low = try blank(a, p.output_bits);
    errdefer low.deinit();
    var previous: ?substitution.Result = null;
    defer if (previous) |*prev| prev.deinit();
    const initial = p.limits.operations - result.operations;
    var fuel = initial;
    var peak: usize = 0;
    for (r.phases) |stage| {
        var now = try substitution.evaluate(a, p.output_bits, stage.terms, stage.parameters, .{ .max_ops = fuel, .max_states = stage.max_states });
        errdefer now.deinit();
        fuel -= now.operations;
        peak = @max(peak, now.peak_states);
        const before = if (previous) |prev| prev.retained else result.original;
        for (before.data, high.data, low.data, 0..) |src, *h, *l, i| {
            var x = try now.total(a, i);
            defer x.deinit(a);
            if (!try src.eql(a, x)) return error.PhaseMismatch;
            try h.append(a, now.high.data[i], false);
            try l.append(a, now.low.data[i], false);
        }
        if (previous) |*prev| prev.deinit();
        previous = now;
    }
    const last = if (previous) |prev| prev.retained else result.original;
    if (!try last.eql(result.retained)) return error.TaskMismatch;
    const out = Certificate{ .result = result, .high = high, .low = low, .phase_operations = initial - fuel, .peak_states = peak };
    try out.check(a, r.z);
    return out;
}

fn twoSteps(a: A) !void {
    const one = program.Program{ .bits = 0, .pins = &.{}, .gates = &.{} };
    const minus = program.Program{ .bits = 0, .pins = &.{}, .gates = &.{try program.Gate.init(&.{}, &.{-1})} };
    const map = [_]Pick{.{ .output = 0, .entries = &.{0} }};
    const ext = [_]Exterior{
        .{ .exponent = 0, .sources = &.{one}, .linear = &map },
        .{ .exponent = 1024, .sources = &.{one}, .linear = &map },
        .{ .exponent = -4096, .sources = &.{one}, .linear = &map },
    };
    const simple = Block{ .layout = .{ .tasks = 1, .q = 1, .bases = &.{}, .messages = &.{}, .positions = &.{} }, .recipes = &.{} };
    var s = [_]Setting{.{ .eta = 0, .exponent = 0, .blocks = &.{simple} }};
    var p = Problem{ .output_bits = 0, .specs = &.{.{ .size = 16, .bases = &.{} }}, .exterior = &ext, .settings = &s, .limits = .{ .log_h = 8, .q = 1, .final = .{ .numerator = 1 }, .extra = 0, .operations = 100_000, .tasks = budget } };
    const parameters = substitution.Parameters{ .level = 512, .u = 1024, .b = 1, .delta = 1, .max_fee = 2048, .extra = 0 };
    const rates = try parameters.rates();
    var row = substitution.Row{ .one = true, .value = .{} };
    defer row.value.deinit(a);
    try row.value.high.add(a, .{ .m = 1, .exp = rates.high }, false);
    try row.value.low.add(a, .{ .m = 1, .exp = -rates.low }, false);
    try row.value.z.add(a, .{ .m = 1, .exp = 0 }, false);
    try row.value.z.append(a, row.value.high, true);
    try row.value.z.append(a, row.value.low, true);
    const terms1 = [_]substitution.Term{
        .{ .exterior = one, .blocks = &.{.{ .copies = 1, .fee = 2048, .rows = &.{row} }}, .exponent = 0 },
        .{ .exterior = one, .blocks = &.{}, .exponent = 1024 },
        .{ .exterior = one, .blocks = &.{}, .exponent = -4096 },
    };
    var terms2 = [_]substitution.Term{
        .{ .exterior = one, .blocks = &.{}, .exponent = 0 },
        .{ .exterior = minus, .blocks = &.{}, .exponent = rates.high },
        .{ .exterior = minus, .blocks = &.{}, .exponent = -rates.low },
    };
    var steps = [_]Phase{
        .{ .parameters = parameters, .terms = &terms1 },
        .{ .parameters = parameters, .terms = &terms2 },
    };
    const z = Accuracy{ .z = 256, .factor = 256, .phases = &steps };
    var got = try verify(a, p, z);
    defer got.deinit();
    try t.expectEqual(1024, got.high.data[0].valuation().?);
    try t.expectEqual(-4096, got.low.data[0].valuation().?);
    try t.expectEqual(0, got.result.retained.data[0].logFloor().?);
    try t.expectEqual(0, got.result.paths.data[0].logFloor().?);
    try t.expect(got.peak_states > 0);
    try got.check(a, 256);
    try got.low.data[0].add(a, .{ .m = 1, .exp = -255 }, false);
    try t.expectError(error.Inaccurate, got.check(a, 256));
    steps[1].parameters.level = 511;
    try t.expectError(error.PhasePrecision, verify(a, p, z));
    steps[1].parameters.level = 512;
    terms2[1].exponent += 1;
    try t.expectError(error.PhaseMismatch, verify(a, p, z));
    terms2[1].exponent -= 1;
    s[0].exponent = 1;
    try t.expectError(error.TaskMismatch, verify(a, p, z));
    s[0].exponent = 0;
    p.limits.final.numerator = 0;
    try t.expectError(error.InvalidPrecision, verify(a, p, z));
}

test "two actual substitutions use both tails and a signed outer term" {
    try twoSteps(t.allocator);
}

test "three settings with cancellation exceed one free path bit" {
    const a = t.allocator;
    const one = program.Program{ .bits = 0, .pins = &.{}, .gates = &.{} };
    const rows = [_]Pick{ .{ .output = 0, .entries = &.{0} }, .{ .output = 0, .entries = &.{0}, .negative = true } };
    const item = Setting{ .eta = 0, .exponent = 0, .blocks = &.{.{ .layout = .{ .tasks = 1, .q = 1, .bases = &.{}, .messages = &.{}, .positions = &.{} }, .recipes = &.{} }} };
    var p = Problem{ .output_bits = 0, .specs = &.{.{ .size = 256, .bases = &.{} }}, .exterior = &.{.{ .sources = &.{one}, .linear = &rows, .exponent = 0 }}, .settings = &.{ item, item, item }, .limits = .{ .log_h = 8, .q = 1, .final = .{ .numerator = 1 }, .extra = 0, .operations = 20000, .tasks = budget } };
    try t.expectError(error.PathBudgetExceeded, evaluate(a, p));
    p.limits.extra = 2;
    var c = try verify(a, p, .{ .z = 256, .factor = 256, .phases = &.{} });
    defer c.deinit();
    try t.expectEqual(0, c.result.retained.data[0].signum());
    const paths = try c.result.paths.data[0].toDyadic();
    try t.expectEqual(3, paths.m);
    try t.expectEqual(1, paths.exp);
}

fn allocations(a: A) !void {
    const g = program.Gate.sign(0);
    const e = program.Program{ .bits = 1, .pins = &.{0}, .gates = &.{g} };
    const n = try tree.Tree.fromLeaf(.{ .legs = 1, .data = &.{ 1, -1 } });
    var recipe = try (tree.Tree{ .nodes = &.{n} }).prepare(a, budget.lookup);
    defer recipe.deinit();
    const b = Block{ .layout = .{ .tasks = 1, .q = 1, .bases = &.{.{ .legs = 1, .owners = &.{0} }}, .messages = &.{}, .positions = &.{.{ .task = 0, .recipe = 0, .fields = &.{.{ .port = .{ .open = .{ .base = 0, .leg = 0, .group = 0 } } }} }} }, .recipes = &.{recipe} };
    const p = Problem{ .output_bits = 1, .specs = &.{.{ .size = 256, .bases = &.{.{ .legs = 1, .intervals = 1 }} }}, .exterior = &.{.{ .sources = &.{e}, .linear = &.{ .{ .output = 0, .entries = &.{0} }, .{ .output = 1, .entries = &.{1} } }, .exponent = 0 }}, .settings = &.{.{ .eta = 0, .exponent = 0, .blocks = &.{b} }}, .limits = .{ .log_h = 8, .q = 1, .final = .{ .numerator = 1 }, .extra = 0, .operations = 5000, .tasks = budget } };
    const accuracy = Accuracy{ .z = 256, .factor = 256, .phases = &.{.{ .parameters = .{ .level = 512, .u = 512, .b = 1, .delta = 1, .max_fee = 1, .extra = 0 }, .terms = &.{.{ .exterior = e, .exponent = 0, .blocks = &.{} }} }} };
    var c = try verify(a, p, accuracy);
    defer c.deinit();
    try t.expectEqual(-1, c.result.retained.data[1].signum());
}
test "all allocation failures when a lookup and a substitution share the budget" {
    try t.checkAllAllocationFailures(t.allocator, allocations, .{});
}
