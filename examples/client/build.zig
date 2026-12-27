const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const dep = b.dependency("atg", .{ .target = target, .optimize = optimize });
    const exe = b.addExecutable(.{
        .name = "atg-example",
        .root_module = b.createModule(.{
            .root_source_file = b.path("main.zig"),
            .target = target,
            .optimize = optimize,
            .imports = &.{.{ .name = "atg", .module = dep.module("atg") }},
        }),
    });
    const controller = b.addExecutable(.{
        .name = "atg-self",
        .root_module = b.createModule(.{
            .root_source_file = b.path("controller.zig"),
            .target = target,
            .optimize = optimize,
            .imports = &.{.{ .name = "atg", .module = dep.module("atg") }},
        }),
    });
    b.step("self", "Generate a board and replay the controller").dependOn(&b.addRunArtifact(controller).step);
    b.installArtifact(exe);
    b.step("run", "Compute the example and check the answer").dependOn(&b.addRunArtifact(exe).step);
}
