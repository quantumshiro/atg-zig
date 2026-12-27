//! Section 12. A fixed layout, a permutation of tagged words, the
//! maximally packed probes and their exact grid potential are separate
//! objects. Local tests reuse finite metric advice for each ball.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
pub const layout = @import("probe_plan.zig");
pub const colors = @import("probe_colors.zig");
pub const switches = @import("probe_switch.zig");
test {
    _ = switches;
}
pub const route = @import("probe_route.zig");
pub const sampler = @import("probe_joins.zig");
pub const pack = @import("probe_pack.zig");
pub const core = @import("probe_core.zig");
pub const exact = @import("probe_exact.zig");

pub const Blueprint = layout.Blueprint;
pub const Plan = layout.Plan;
pub const Route = route.Route;
pub const Joins = sampler.Joins;
pub const Packing = pack.Packing;
pub const Core = core.Core;
pub const Grid = exact.Grid;
pub const Scale = exact.Scale;

pub const Selection = struct {
    marks: []const ?usize,
    packing: Packing,
    installed: core.Installed,

    pub fn deinit(s: *Selection, a: Allocator) void {
        s.installed.deinit();
        s.packing.deinit(a);
        a.free(s.marks);
        s.* = undefined;
    }
};

pub const Result = struct {
    value: exact.Report,
    marked: usize,
    probes: usize,
    /// Number of chains with a marked displacement that fell by half.
    halved: usize,
};
pub const Measured = struct {
    exact: Result,
    before: core.Survey,
    after: core.Survey,
};

/// Holds the fixed plan and the realized path of each word. The join
/// tables are borrowed and must remain valid for this object's lifetime.
pub const Experiment = struct {
    grid: Grid,
    plan: Plan,
    route: Route,
    core: Core,
    length: usize,

    pub fn init(a: Allocator, grid: Grid, mode: layout.Mode, joins: Joins, permutation: []const usize) !Experiment {
        var p = try Plan.init(a, grid.g, grid.w, mode);
        errdefer p.deinit(a);
        try joins.validate(p);
        const length = math.cast(usize, try p.spec.chain(grid.k)) orelse return error.Overflow;
        var r = try Route.init(a, p, permutation);
        errdefer r.deinit(a);
        const c = try Core.init(a, p, r, joins, grid.k, grid.m);
        return .{ .grid = grid, .plan = p, .route = r, .core = c, .length = length };
    }
    pub fn deinit(e: *Experiment, a: Allocator) void {
        e.core.deinit(a);
        e.route.deinit(a);
        e.plan.deinit(a);
        e.* = undefined;
    }

    pub fn select(e: Experiment, a: Allocator, s: Scale, x: []const u128) !Selection {
        const marks = try a.alloc(?usize, e.grid.tiles);
        errdefer a.free(marks);
        try e.grid.marks(s, x, marks);
        var packing = try pack.select(a, e.plan, e.route, e.core.tables, marks, e.length);
        errdefer packing.deinit(a);
        const installed = try core.Installed.init(a, e.plan, e.route, e.core.tables, packing, marks);
        return .{ .marks = marks, .packing = packing, .installed = installed };
    }

    /// The sampler test can be exponential in the list width. It is
    /// independent of the permutation and can be done once per table.
    pub fn verifySamplers(e: Experiment, a: Allocator) !void {
        try e.core.tables.verify(a, e.plan, e.grid.k);
    }

    fn result(e: Experiment, z: Selection, s: Scale, x: []const u128, y: []const u128) !Result {
        const probes = z.packing.count();
        const v = try e.grid.inspect(s, x, y, probes);
        var marked: usize = 0;
        for (z.marks) |m| if (m != null) {
            marked += 1;
        };
        var halved: usize = 0;
        for (0..probes) |i| {
            const group = z.packing.records[i * e.length ..][0..e.length];
            for (group) |l| {
                const j = e.plan.n + l * (2 * e.grid.k) + z.marks[l].?;
                if (2 * (y[j] -| e.grid.pivot) <= x[j] -| e.grid.pivot) {
                    halved += 1;
                    break;
                }
            }
        }
        return .{ .value = v, .marked = marked, .probes = probes, .halved = halved };
    }

    pub fn inspect(e: Experiment, a: Allocator, s: Scale, x: []const u128, y: []const u128) !Result {
        var z = try e.select(a, s, x);
        defer z.deinit(a);
        return e.result(z, s, x, y);
    }

    /// Estimate the normalized discrepancy at the original grid array
    /// and after installation. Both providers may specialize their advice
    /// to the supplied ball. The scalar margin itself stays exact.
    pub fn measure(e: Experiment, a: Allocator, s: Scale, x: []const u128, y: []const u128, initial: anytype, updated: anytype) !Measured {
        var z = try e.select(a, s, x);
        defer z.deinit(a);
        const report = try e.result(z, s, x, y);
        const data = try a.alloc(f64, e.grid.count);
        defer a.free(data);
        const step: f64 = @floatFromInt(e.grid.step);
        for (x, data) |num, *v| v.* = @as(f64, @floatFromInt(num)) / step;
        const before = try core.survey(a, e.core, data, null, initial);
        for (y, data) |num, *v| v.* = @as(f64, @floatFromInt(num)) / step;
        const after = try core.survey(a, e.core, data, z.installed, updated);
        return .{ .exact = report, .before = before, .after = after };
    }
};

test "grid experiment selects the full prescribed chain length and detects halving" {
    const t = std.testing;
    const a = t.allocator;
    const p = try Grid.init(7, 1, 1, 8, 2);
    var permutation: [128]usize = undefined;
    for (&permutation, 0..) |*x, i| x.* = 127 - i;
    var e = try Experiment.init(a, p, .small, .{}, &permutation);
    defer e.deinit(a);
    try e.verifySamplers(a);
    const x = try a.alloc(u128, p.count);
    defer a.free(x);
    const y = try a.alloc(u128, p.count);
    defer a.free(y);
    @memset(x[0..128], 0);
    @memset(y[0..128], 0);
    @memset(x[128..], p.pivot + p.step);
    @memset(y[128..], p.pivot);
    const r = try e.inspect(a, .{}, x, y);
    try t.expectEqual(128 * 19, r.marked);
    try t.expectEqual(19, r.probes);
    try t.expectEqual(19, r.halved);
    try t.expect(r.value.margin.num > 0);
    try t.expect(r.value.heavy);
}

test "small exact survey reuses core balls and counts every root" {
    const t = std.testing;
    const a = t.allocator;
    const p = try Grid.init(1, 1, 1, 8, 2);
    var e = try Experiment.init(a, p, .small, .{}, &.{ 1, 0 });
    defer e.deinit(a);
    var x: [78]u128 = @splat(8);
    x[0] = 0;
    x[1] = 0;
    var y = x;
    y[2] = 9;
    const table = core.Uniform{ .entries = &.{.frame} };
    const r = try e.measure(a, .{}, &x, &y, table, table);
    try t.expectEqual(0, r.exact.probes);
    try t.expectEqual(0, r.before.normalized);
    try t.expectEqual(120, r.after.normalized);
    try t.expectEqual(r.before.roots, e.core.roots);
    try t.expect(r.exact.value.margin.num > 0);
}

test "exact integer and floating formulas agree away from a tie" {
    const t = std.testing;
    const p = try Grid.init(2, 1, 1, 7, 2);
    const f = try @import("potential.zig").Parameters.init(4, 1, 1, 7, 2);
    var x: [156]u128 = undefined;
    var y: [156]u128 = undefined;
    var u: [156]f64 = undefined;
    var v: [156]f64 = undefined;
    for (0..x.len) |i| {
        x[i] = (5 * i + 1) % 33;
        y[i] = (3 * i + 8) % 33;
        u[i] = @as(f64, @floatFromInt(x[i])) / 4;
        v[i] = @as(f64, @floatFromInt(y[i])) / 4;
        try t.expectApproxEqAbs(try f.gradient(i, u[i]), (try p.gradient(i, x[i])).toFloat(), 1e-12);
    }
    const r = try p.inspect(.{ .num = 3, .den = 4 }, &x, &y, 3);
    try t.expectApproxEqAbs(try f.excess(0.75, &u), r.excess.toFloat(), 1e-12);
    try t.expectApproxEqAbs(try f.value(&u), r.value.toFloat(), 1e-12);
    try t.expectApproxEqAbs(try f.divergence(&v, &u), r.divergence.toFloat(), 1e-12);
    try t.expectApproxEqAbs(try f.margin(0.75, &u, &v, 3), r.margin.toFloat(), 1e-12);
}
