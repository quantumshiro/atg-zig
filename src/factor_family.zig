//! Enumerate all settings for a single §10.3 substep. Histogram choices
//! determine the wiring before the digit menu is known. All digit choices
//! reuse the checked subtrees and re-encode the final node only.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;
const motif = @import("motif.zig");
const graph = @import("factor_graph.zig");
const fuse = @import("factor_fusion.zig");
const energy = @import("energy.zig");
const reports = @import("shrink_reports.zig");
const shrink = @import("shrink.zig");
const tree = @import("task_tree.zig");
const trace = @import("factor_trace.zig");
const Sum = @import("wide.zig").Sum;

pub const Limits = struct {
    profiles: usize = 256,
    terms: usize = 4096,
    /// Aggregate number of positions in all the variants.
    positions: usize = 1 << 22,
};

pub const Term = struct {
    group: usize,
    index: usize,
    levels: []const usize,
    exponent: i256,
    view: graph.View,
    keep: bool,
};

pub const Group = struct {
    counts: []const []const usize,
    stage: fuse.Stage,
    first: usize,
    end: usize,
    keep: bool,
};

pub const Result = struct {
    allocator: A,
    full: Sum = .{},
    kept: Sum = .{},
    discarded: Sum = .{},
    assignments: u128 = 0,
    surviving: u128 = 0,
    kept_surviving: u128 = 0,
    work: u128 = 0,

    pub fn deinit(r: *Result) void {
        r.full.deinit(r.allocator);
        r.kept.deinit(r.allocator);
        r.discarded.deinit(r.allocator);
        r.* = undefined;
    }
};

pub const Family = struct {
    store: graph.Store,
    groups: []Group,
    terms: []const Term,
    start: i256,
    retained: usize,

    pub fn deinit(f: *Family) void {
        for (f.groups) |*g| g.stage.deinit();
        f.store.deinit();
        f.* = undefined;
    }

    /// Include both cuts when computing the complete equality. The kept
    /// subfamily alone is the output of the truncated transformation.
    pub fn replay(f: Family, a: A, old: graph.View, open: []const u1, max_work: u128) !Result {
        const before = try old.contract(a, open, max_work);
        var r = Result{ .allocator = a, .work = before.work };
        errdefer r.deinit();
        for (f.terms) |term| {
            const v = try term.view.contract(a, open, max_work - r.work);
            r.work += v.work;
            r.assignments = try math.add(u128, r.assignments, v.assignments);
            r.surviving = try math.add(u128, r.surviving, v.surviving);
            var sum = try Sum.fromInt(a, v.value);
            defer sum.deinit(a);
            const exp = math.cast(i128, term.exponent) orelse return error.Exponent;
            try r.full.appendShifted(a, sum, exp, false);
            if (term.keep) {
                try r.kept.appendShifted(a, sum, exp, false);
                r.kept_surviving = try math.add(u128, r.kept_surviving, v.surviving);
            } else try r.discarded.appendShifted(a, sum, exp, false);
        }
        var src = try Sum.fromInt(a, before.value);
        defer src.deinit(a);
        var expected = try src.shifted(a, math.cast(i128, f.start) orelse return error.Exponent, false);
        defer expected.deinit(a);
        if (!try r.full.eql(a, expected)) return error.IncorrectIdentity;
        try expected.append(a, r.discarded, true);
        if (!try r.kept.eql(a, expected)) return error.IncorrectRetainedValue;
        return r;
    }

    /// Regenerate a selected term through the full public and local
    /// issuer. Compare every argument number and every serialized table.
    pub fn check(f: Family, a: A, i: usize, layout: energy.Layout, old: graph.View, b: motif.Book, cfg: fuse.Config) !void {
        if (i >= f.terms.len) return error.InvalidIndex;
        const term = f.terms[i];
        if (term.group >= f.groups.len) return error.InvalidGroup;
        const group = f.groups[term.group];
        if (i < group.first or i >= group.end or term.index != i - group.first) return error.InvalidIndex;
        const digits = try a.alloc(usize, group.stage.summed.len);
        defer a.free(digits);
        try group.stage.digits(term.index, digits);
        if (!std.mem.eql(usize, term.levels, digits)) return error.InvalidLevel;
        var full = cfg;
        full.reports.high = math.maxInt(u128);
        full.reports.low = math.maxInt(u128);
        var fresh = try fuse.compile(a, layout, old, b, .{ .counts = group.counts, .levels = digits }, full);
        defer fresh.deinit();
        const q = fresh.step.decision;
        const keep = q.totals.high <= cfg.reports.high and q.totals.low <= cfg.reports.low;
        if (term.exponent != q.exponent or term.keep != keep or group.keep != keep) return error.IncorrectReport;
        const x = term.view;
        const y = fresh.output.view;
        try x.validate(a, cfg.graph);
        var proof = try trace.issue(a, old, fresh, x, b, .{ .counts = group.counts, .levels = digits }, full);
        defer proof.deinit();
        try proof.validate();
        if (x.bases != y.bases or x.lanes != y.lanes or x.degree != y.degree or x.wires.len != y.wires.len) return error.FieldMismatch;
        for (x.wires, y.wires) |u, v| if (!std.meta.eql(u, v)) return error.FieldMismatch;
        for (x.sites, y.sites) |u, v| {
            if (!std.mem.eql(usize, u.open, v.open)) return error.InvalidPin;
            if (!std.mem.eql(u1, x.recipes[u.recipe].header, y.recipes[v.recipe].header)) return error.MissingValue;
        }
    }
};

fn variant(mem: A, s: fuse.Stage, group: usize, index: usize, keep: bool, cfg: fuse.Config) !Term {
    const levels = try mem.alloc(usize, s.summed.len);
    try s.digits(index, levels);
    var view = s.output.view;
    var exp = s.step.decision.exponent;
    if (index != 0) {
        const recipes = try mem.dupe(tree.Prepared, view.recipes);
        for (levels, recipes) |level, *recipe| {
            if (level == 0) continue;
            if (level >= cfg.reports.levels) return error.LevelExceeded;
            const nodes = try mem.dupe(tree.Node, recipe.tree.nodes);
            const root = &nodes[nodes.len - 1];
            if (root.body != .join or level > root.body.join.summed) return error.InvalidLevel;
            root.body.join.level = level;
            recipe.* = try (tree.Tree{ .nodes = nodes }).prepare(mem, cfg.graph.lookup);
            exp = try math.add(i256, exp, level);
        }
        view.recipes = recipes;
        if (@abs(exp) > cfg.reports.exponent) return error.Exponent;
    }
    return .{ .group = group, .index = index, .levels = levels, .exponent = exp, .view = view, .keep = keep };
}

pub fn generate(a: A, layout: energy.Layout, old: graph.View, b: motif.Book, cfg: fuse.Config, limits: Limits) !Family {
    try old.validate(a, cfg.graph);
    try old.matches(a, layout);
    var store = try graph.Store.init(a);
    errdefer store.deinit();
    const mem = store.mem();
    var input = try shrink.Input.init(a, layout, cfg.reports.fields);
    defer input.deinit();
    const profiles = try a.alloc(motif.Profile, input.widths.len);
    defer a.free(profiles);
    var n: usize = 1;
    for (profiles, input.widths) |*p, v| {
        p.* = try motif.Profile.find(a, b, v);
        if (p.size > limits.profiles / n) return error.ProfileLimit;
        n *= p.size;
    }
    const initial = try mem.alloc(usize, layout.bases * (layout.lanes / input.packing.shape.K));
    @memset(initial, 0);
    const groups = try mem.alloc(Group, n);
    var done: usize = 0;
    errdefer for (groups[0..done]) |*g| g.stage.deinit();
    var terms: std.ArrayList(Term) = .empty;
    var retained: usize = 0;
    var full = cfg;
    full.reports.high = math.maxInt(u128);
    full.reports.low = math.maxInt(u128);
    var left = limits.positions;
    for (groups, 0..) |*g, j| {
        var address = j;
        const counts = try mem.alloc([]const usize, profiles.len);
        for (profiles, counts) |p, *dst| {
            const v = try mem.alloc(usize, p.types);
            try p.unrank(address % p.size, v);
            address /= p.size;
            dst.* = v;
        }
        g.* = .{ .counts = counts, .stage = try fuse.compile(a, layout, old, b, .{ .counts = counts, .levels = initial }, full), .first = terms.items.len, .end = undefined, .keep = false };
        done += 1;
        const q = g.stage.step.decision.totals;
        g.keep = q.high <= cfg.reports.high and q.low <= cfg.reports.low;
        const count = try g.stage.levels();
        if (count > limits.terms - terms.items.len) return error.TermLimit;
        if (count > left / initial.len) return error.PositionLimit;
        left -= count * initial.len;
        if (g.keep) retained += count;
        for (0..count) |i| try terms.append(mem, try variant(mem, g.stage, j, i, g.keep, cfg));
        g.end = terms.items.len;
    }
    return .{ .store = store, .groups = groups, .terms = terms.items, .start = cfg.exponent, .retained = retained };
}

test "two numbered terms, a genuine carry and a signed external input" {
    const a = t.allocator;
    const n = try @import("slots.zig").Shape.minimum(2);
    const w = try a.alloc(usize, n);
    defer a.free(w);
    @memset(w, 0);
    const empty = try a.dupe(usize, w);
    defer a.free(empty);
    w[0] = 1;
    var arcs: [4]energy.Arc = undefined;
    for (&arcs, 0..) |*arc, i| arc.* = .{ .from = i / 2, .to = (i / 2) ^ 1, .shift = i, .widths = if (i == 0) w else empty };
    const g = energy.Layout{ .bases = 2, .lanes = n, .arcs = &arcs };
    var cfg = fuse.Config{
        .bounds = .{ .m = 1, .j = try @import("algebra.zig").Rational.init(63, 32), .c = @import("algebra.zig").Rational.int(300) },
        .reports = .{ .fields = 1 << 18, .high = 32, .low = 32, .population = 64, .levels = 64, .exponent = 1000 },
    };
    cfg.exponent = -9;
    const truth = @import("task_truth.zig");
    var unit = try truth.compile(a, 0, &.{1}, cfg.graph.lookup);
    defer unit.deinit();
    var start = try truth.compile(a, 2, &.{ 1, 1, -1, -1 }, cfg.graph.lookup);
    defer start.deinit();
    var end = try truth.compile(a, 1, &.{ 1, 1 }, cfg.graph.lookup);
    defer end.deinit();
    var store = try graph.Store.init(a);
    defer store.deinit();
    const sites = try store.mem().alloc(graph.Site, 2 * n);
    @memset(sites, .{ .open = &.{}, .recipe = 0 });
    sites[0] = .{ .open = &.{0}, .recipe = 1 };
    sites[n].recipe = 2;
    const before = try graph.assemble(store.mem(), 2, n, 2, sites, &.{ unit.prepared, start.prepared, end.prepared }, &.{.{ .arc = 0, .from = 0, .to = n, .width = 1 }}, cfg.graph);
    // The unobserved AM bit gives the product a factor two. Its low
    // digit is zero for every assignment. Both copies have weight 1/4.
    const eq: []const i8 = &.{ 1, 0, 0, 1 };
    const k = motif.Term{ .widths = .{ 0, 1, 1, 0, 0, 0, 0, 1 }, .exponent = -2, .maps = .{ .dense = .{ &.{ 1, 1 }, &.{1}, eq, eq, &.{ 1, 0, 0, 1, 1, 0, 0, 1 }, &.{1} } } };
    var b = try motif.Book.init(a, 1, 1, &.{.{ .direction = .{ 0, 1 }, .terms = &.{ k, k } }}, .{});
    defer b.deinit();
    var family = try generate(a, g, before, b, cfg, .{});
    defer family.deinit();
    try t.expectEqual(2, family.groups.len);
    try t.expectEqual(16, family.terms.len);
    try t.expectEqual(16, family.retained);
    var out = try @import("factor_tasks.zig").fromFamily(a, family, true, .{});
    defer out.deinit();
    try t.expectEqual(16, out.terms.len);
    try t.expect(out.recipes.len < family.terms[0].view.recipes.len);
    try t.expectEqual(0, (try family.terms[0].view.contract(a, &.{0}, 1 << 30)).surviving);
    for ([_]u1{ 0, 1 }) |pin| {
        var result = try family.replay(a, before, &.{pin}, 1 << 36);
        defer result.deinit();
        var expected = try Sum.fromAtom(a, .{ .m = if (pin == 1) -1 else 1, .exp = -8 });
        defer expected.deinit(a);
        try t.expect(try expected.eql(a, result.full));
        try t.expectEqual(4, result.surviving);
        var task = try out.contract(a, &.{pin}, 1 << 36);
        defer task.deinit();
        try t.expect(try task.value.eql(a, result.kept));
        try t.expectEqual(task.paths, result.kept_surviving);
        try t.expectEqual(0, result.discarded.signum());
    }
    try family.check(a, 1, g, before, b, cfg);
    try family.check(a, 15, g, before, b, cfg);
    const word = &@constCast(family.terms[1].levels)[0];
    word.* += 1;
    try t.expectError(error.InvalidLevel, family.check(a, 1, g, before, b, cfg));
    word.* -= 1;
    try t.expectError(error.ProfileLimit, generate(a, g, before, b, cfg, .{ .profiles = 1 }));
    try t.expectError(error.TermLimit, generate(a, g, before, b, cfg, .{ .terms = 15 }));
}
