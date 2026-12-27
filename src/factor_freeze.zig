//! Restrict forced shared bits before lowering a branch to signed RAM.
//! Keep all open inputs, including the endpoints of earlier cuts.
const std = @import("std");
const A = std.mem.Allocator;
const graph = @import("factor_graph.zig");
const tree = @import("task_tree.zig");
const truth = @import("task_truth.zig");

const Small = struct {
    n: usize,
    rows: [16]i8 = undefined,
    fixed: [4]?u1 = @splat(null),

    fn bit(s: Small, row: usize, j: usize) u1 {
        return @truncate(row >> @intCast(s.n - 1 - j));
    }
    fn force(s: Small, j: usize) ?u1 {
        var value: ?u1 = null;
        for (s.rows[0 .. @as(usize, 1) << @intCast(s.n)], 0..) |v, i| {
            if (v == 0) continue;
            const b = s.bit(i, j);
            if (value != null and value.? != b) return null;
            value = b;
        }
        // A zero table allows an arbitrary choice.
        return value orelse 0;
    }
    fn restrict(s: Small, mem: A, lim: tree.Limits) !tree.Prepared {
        var data: [16]i8 = undefined;
        var k: usize = 0;
        // Lexicographic filtering preserves the order of the free legs.
        rows: for (s.rows[0 .. @as(usize, 1) << @intCast(s.n)], 0..) |v, i| {
            for (s.fixed[0..s.n], 0..) |x, j| {
                if (x != null and s.bit(i, j) != x.?) continue :rows;
            }
            data[k] = v;
            k += 1;
        }
        var b = truth.Builder{ .mem = mem };
        _ = try b.leaf(.{ .legs = std.math.log2_int(usize, k), .data = data[0..k] });
        return (try b.finish()).prepare(mem, lim);
    }
};

/// A single simultaneous round. Only inspect wires whose two local
/// factors each fit one four-bit table. Caller owns the arena and has
/// already validated the source view.
pub fn round(a: A, mem: A, g: graph.View, limits: graph.Limits, budget: *u128) !graph.View {
    if (g.shared == 0) return g;
    const rows = try a.alloc(Small, g.sites.len);
    defer a.free(rows);
    for (g.sites, rows) |site, *s| {
        const r = g.recipes[site.recipe];
        s.* = .{ .n = r.inputs };
        if (r.inputs > 4 or r.inputs == site.open.len) continue;
        var args: [4]u1 = undefined;
        for (s.rows[0 .. @as(usize, 1) << @intCast(s.n)], 0..) |*v, i| {
            if (r.cost() >= budget.*) return error.OperationBudgetExceeded;
            budget.* -= r.cost() + 1;
            for (args[0..s.n], 0..) |*x, j| x.* = s.bit(i, j);
            v.* = try r.evaluate(a, args[0..s.n]);
        }
    }
    const fields = try a.alloc(graph.Field, g.wires.len);
    defer a.free(fields);
    var count: usize = 0;
    var changed = false;
    for (g.wires) |w| {
        var f = w.field;
        const left = &rows[f.from];
        const right = &rows[f.to];
        if (left.n <= 4 and right.n <= 4) {
            for (0..w.field.width) |i| {
                const x = w.send + i;
                const y = w.receive + i;
                const b = left.force(x) orelse right.force(y) orelse continue;
                left.fixed[x] = b;
                right.fixed[y] = b;
                f.width -= 1;
                changed = true;
            }
        }
        if (f.width > 0) {
            fields[count] = f;
            count += 1;
        }
    }
    if (!changed) return g;
    const sites = try mem.dupe(graph.Site, g.sites);
    const recipes = try mem.alloc(tree.Prepared, sites.len);
    for (sites, rows, recipes, 0..) |*site, s, *dst, i| {
        dst.* = if (std.mem.allEqual(?u1, &s.fixed, null)) g.recipes[site.recipe] else try s.restrict(mem, limits.lookup);
        site.recipe = i;
    }
    // assemble borrows site and recipe slices, and copies fields into wires.
    return graph.assemble(mem, g.bases, g.lanes, g.degree, sites, recipes, fields[0..count], limits);
}
