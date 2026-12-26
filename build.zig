const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const mod = b.addModule("atg", .{
        .root_source_file = b.path("src/root.zig"),
        .target = target,
        .optimize = optimize,
    });
    const tests = b.addTest(.{ .root_module = mod });
    const run_tests = b.addRunArtifact(tests);
    b.step("test", "Run the ATG tests").dependOn(&run_tests.step);
    b.default_step.dependOn(&run_tests.step);

    const demo = b.addExecutable(.{
        .name = "atg-demo",
        .root_module = b.createModule(.{
            .root_source_file = b.path("examples/demo.zig"),
            .target = target,
            .optimize = optimize,
            .imports = &.{.{ .name = "atg", .module = mod }},
        }),
    });
    b.step("demo", "Reproduce the examples from the paper").dependOn(&b.addRunArtifact(demo).step);

    const emit = b.addExecutable(.{
        .name = "atg-lean-cases",
        .root_module = b.createModule(.{
            .root_source_file = b.path("tools/lean_cases.zig"),
            .target = b.graph.host,
            .optimize = optimize,
            .imports = &.{.{ .name = "atg", .module = mod }},
        }),
    });
    emit.root_module.addImport("zig_sources", b.createModule(.{
        .root_source_file = b.path("src/zig_sources.zig"),
    }));
    b.step("lean-cases", "Write generated Lean obligations to stdout").dependOn(&b.addRunArtifact(emit).step);
    const cases = b.addRunArtifact(emit).captureStdOut(.{ .basename = "Cases.lean" });
    const checks = b.addSystemCommand(&.{ "python3", "verify/offline.py" });
    checks.addFileArg(cases);
    const verify = b.step("verify", "Run Zig tests and kernel-check the Lean bridge and live Zig data");
    verify.dependOn(&checks.step);
    verify.dependOn(&run_tests.step);
    const negative = b.addSystemCommand(&.{ "python3", "verify/offline.py", "--negative" });
    negative.addFileArg(cases);
    b.step("verify-negative", "Require Lean to reject altered arithmetic and geometry certificates").dependOn(&negative.step);
}
