//! Reproducible finite search over six schedules for 64 signed networks.
//! Run separately with the command in docs/chain.md.
const std = @import("std");
const f = @import("atg").factors;

fn fill(r: std.Random, xs: []i8) void {
    for (xs) |*x| x.* = r.intRangeAtMost(i8, -1, 1);
}

test "nonuniform signed pairs on shifted rails" {
    const a = std.testing.allocator;
    var seed = std.Random.DefaultPrng.init(3319);
    const r = seed.random();
    var saved: usize = 0;
    var changed: usize = 0;
    for (0..64) |k| {
        var l: [8]i8 = undefined;
        var m: [8]i8 = undefined;
        var n: [4]i8 = undefined;
        fill(r, &l);
        fill(r, &m);
        fill(r, &n);
        var s = try f.source.compile(a, .{ .bits = 3, .pins = &.{0}, .copies = 2, .shifts = &.{ 0, k % 2, k / 2 % 2 }, .vertices = &.{
            .{ .ids = &.{ 0, 1 }, .data = &l, .uniform = false },
            .{ .ids = &.{ 2, 1 }, .data = &m, .uniform = false },
            .{ .ids = &.{2}, .data = &n, .uniform = false },
        } }, .{});
        defer s.deinit();
        const x = f.chain.Input{ .view = s.view, .layout = s.layout, .exponent = -34 };
        var y = try f.search.find(a, x, .{ .actions = &.{ .freeze, .compact }, .depth = 2 });
        defer y.deinit();
        try std.testing.expect(y.complete);
        if (y.output.stats.frozen_bits > 0) changed += 1;
        if (y.saved() > 0) {
            saved += 1;
        } else try std.testing.expectEqual(0, y.indices.len);
        for (0..4) |j| {
            const pins = [2]u1{ @truncate(j), @truncate(j >> 1) };
            var z = try y.output.replay(a, x, &pins, 1 << 28);
            defer z.deinit();
            const check = try s.view.contract(a, &pins, 1 << 28);
            try std.testing.expectEqual(check.surviving, z.kept.paths);
            try std.testing.expectEqual(y.cost.total(), z.kept.work + z.discarded.work);
        }
    }
    try std.testing.expect(saved > 0);
    std.debug.print("{d}/64 plans freeze bits, {d}/64 save RAM steps, 256 entries checked\n", .{ changed, saved });
}
