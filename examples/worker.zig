//! Reuse one signed RAM program for all source words and rail coordinates.
const std = @import("std");
const atg = @import("atg");
const ctl = atg.controller;

pub fn main(init: std.process.Init) !void {
    const a = init.gpa;
    const model = ctl.model.Model{
        .rails = 1,
        .catalog = .{
            .selectors = &.{
                .{ .word = .{ .length = 1, .value = 0 }, .exponent = 0 },
                .{ .word = .{ .length = 1, .value = 1 }, .exponent = 1 },
            },
            .descriptors = &.{.{ .word = .{ .length = 0, .value = 0 }, .exponent = 0 }},
            .width = 2,
            .pins = &.{ .{ .source = 3 }, .{ .source = 1 }, .{ .source = 0 }, .{ .literal = 0 } },
        },
        .source = &.{ 0, 1, 0, 0 },
        .graph = .{
            .bits = 4,
            .pins = &.{ 0, 1, 2, 3 },
            .gates = &.{ .equal(0, 2), .equal(1, 3) },
        },
        .settings = &.{},
    };
    var worker = try ctl.digit.Worker.compile(a, model, .{ .old = 0, .shift = 0 }, .{});
    defer worker.deinit();
    const pair = ctl.side.Pair{ .selector = 0, .descriptor = 0 };
    const cost = worker.work();
    const limits = ctl.factor.Limits{ .steps = cost.steps, .words = cost.words };
    const first = try worker.execute(a, pair, model.source, &.{ 0, 1 }, limits);
    const second = try worker.execute(a, pair, &.{ 0, 1, 0, 1 }, &.{ 0, 1 }, limits);
    if (first != 1 or second != 0) return error.UnexpectedDigit;
    var buf: [256]u8 = undefined;
    const line = try std.fmt.bufPrint(&buf, "results={d},{d} kernel={s} live_pairs={d} steps={d} words={d}\n", .{ first, second, @tagName(worker.kernel), worker.index.matches.len, cost.steps, cost.words });
    try std.Io.File.stdout().writeStreamingAll(init.io, line);
}
