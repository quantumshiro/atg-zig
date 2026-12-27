//! Optional larger routing checks. Run with the command in docs/pipeline.md.
const std = @import("std");
const p = @import("atg").potential.probes;
const sw = p.switches;

test "exhaustive eight words" {
    var tags: [8]usize = undefined;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var count: usize = 0;
    for (0..40320) |rank| {
        defer _ = arena.reset(.retain_capacity);
        tags = .{ 0, 1, 2, 3, 4, 5, 6, 7 };
        var x = rank;
        for (0..7) |j| {
            std.mem.swap(usize, &tags[j], &tags[j + x % (8 - j)]);
            x /= 8 - j;
        }
        var net = try sw.Network.compile(arena.allocator(), &tags, 1, .paper, .{});
        defer net.deinit();
        for (tags, 0..) |src, dst| try std.testing.expectEqual(dst, try net.destination(src));
        count += 1;
    }
    try std.testing.expectEqual(40320, count);
}

test "8,192 independent sources at height 18" {
    const a = std.testing.allocator;
    var plan = try p.Plan.init(a, 18, 1, .paper);
    defer plan.deinit(a);
    var advice = try p.colors.Advice.cyclic(a, plan.depth);
    defer advice.deinit(a);
    const pairs = try a.alloc(p.route.Pair, 8192);
    defer a.free(pairs);
    for (pairs, 0..) |*edge, i| edge.* = .{ .src = (i * 177 + 9) % plan.n, .dst = (i * 2031 + 147) % plan.n };
    var path = try p.Route.partial(a, plan, pairs, advice);
    defer path.deinit(a);
    var net = try p.switches.Network.complete(a, plan, path, .{});
    defer net.deinit();
    for (pairs) |pair| try std.testing.expectEqual(pair.dst, try net.destination(pair.src));
}
