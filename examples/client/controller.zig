//! Minimal external client. The plan owns its input and the run owns
//! its verified output. Use the same allocator for both.
const std = @import("std");
const atg = @import("atg");

pub fn main(init: std.process.Init) !void {
    const a = init.gpa;
    const Plan = atg.controller.auto.Plan;
    const code = atg.controller.side.Label{
        .word = .{ .length = 0, .value = 0 },
        .exponent = 0,
    };
    var plan = try Plan.compileFor(a, .{
        .rails = 1,
        .catalog = .{
            .selectors = &.{code},
            .descriptors = &.{code},
            .width = 2,
            .pins = &.{ .{ .source = 0 }, .{ .source = 1 } },
        },
        .graph = .{
            .bits = 4,
            .pins = &.{ 0, 1, 2, 3 },
            .gates = &.{ .equal(0, 2), .equal(1, 3) },
        },
    }, .{});
    defer plan.deinit();
    const estimate = try plan.estimate(a, .{});
    try estimate.check(.{});
    var run = try plan.checked(a, .{});
    defer run.deinit();

    const actual = run.result.stats;
    if (!actual.self_applied or actual.assignments != 12 or plan.settings.len != 2) return error.UnexpectedResult;
    var buf: [256]u8 = undefined;
    const line = try std.fmt.bufPrint(&buf, "settings={d} pins={d} assignments={d} identity_verified=true\n", .{
        plan.settings.len, estimate.layout.channels.per_factor, actual.assignments,
    });
    try std.Io.File.stdout().writeStreamingAll(init.io, line);
}
