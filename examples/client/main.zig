const std = @import("std");
const atg = @import("atg");

pub fn main(init: std.process.Init) !void {
    const a = init.gpa;
    const target = atg.Target{ .sites = 3, .labels = &.{.{ .sites = &.{ 0, 1, 2 }, .dim = 2 }} };
    const points = [_]atg.Point{ .{ 0, 0 }, .{ 1, 0 }, .{ 0.5, @sqrt(3.0) / 2.0 } };
    const prices = try target.prices(a, &points);
    var tensor = try target.dense(atg.Rational, a);
    defer tensor.deinit();
    const rank = try tensor.cutRank(a, &.{0});
    if (rank != try target.cutRank(&.{0}) or rank != 2 or @abs(prices.weight - 1.5) > 1e-12) return error.UnexpectedResult;

    const graph = atg.program.Program{
        .bits = 3,
        .pins = &.{ 0, 1 },
        .gates = &.{ .equal(0, 2), .equal(2, 1) },
    };
    var result = try atg.accelerator.search(a, graph, .{});
    defer result.deinit();
    try result.verify(a, graph);
    var buf: [256]u8 = undefined;
    const line = try std.fmt.bufPrint(&buf, "weight={d:.2} cut_rank={d} operations={d}->{d}\n", .{ prices.weight, rank, result.before, result.after });
    try std.Io.File.stdout().writeStreamingAll(init.io, line);
}
