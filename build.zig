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

    const cli_mod = b.createModule(.{
        .root_source_file = b.path("tools/cli.zig"),
        .target = target,
        .optimize = optimize,
        .imports = &.{.{ .name = "atg", .module = mod }},
    });
    const cli = b.addExecutable(.{ .name = "atg", .root_module = cli_mod });
    const run_cli = b.addRunArtifact(cli);
    if (b.args) |args| run_cli.addArgs(args);
    b.step("cli", "Calculate from JSON (use -- --help)").dependOn(&run_cli.step);
    const install_cli = b.addInstallArtifact(cli, .{});
    b.step("install-cli", "Install the atg executable").dependOn(&install_cli.step);
    const cli_tests = b.addTest(.{ .root_module = cli_mod });
    const run_cli_tests = b.addRunArtifact(cli_tests);
    const smoke = b.step("smoke", "Run CLI checks and all five JSON examples");
    smoke.dependOn(&run_cli_tests.step);
    for ([_]struct { cmd: []const u8, path: []const u8, expect: []const u8 }{
        .{ .cmd = "price", .path = "triangle.json", .expect = "\"weight\": 1.5" },
        .{ .cmd = "compress", .path = "wire.json", .expect = "\"verified\": true" },
        .{ .cmd = "eval", .path = "parity.json", .expect = "\"comparison_verified\": true" },
        .{ .cmd = "plan", .path = "self.json", .expect = "\"assignments\": 12" },
        .{ .cmd = "self", .path = "self.json", .expect = "\"identity_verified\": true" },
        .{ .cmd = "digit", .path = "digit.json", .expect = "\"value\": 1" },
    }) |sample| {
        const check = b.addRunArtifact(cli);
        check.addArg(sample.cmd);
        check.addFileArg(b.path(b.fmt("examples/json/{s}", .{sample.path})));
        check.expectStdOutMatch(sample.expect);
        check.expectExitCode(0);
        smoke.dependOn(&check.step);
    }
    run_tests.step.dependOn(smoke);

    const worker = b.addExecutable(.{
        .name = "atg-worker",
        .root_module = b.createModule(.{
            .root_source_file = b.path("examples/worker.zig"),
            .target = target,
            .optimize = optimize,
            .imports = &.{.{ .name = "atg", .module = mod }},
        }),
    });
    b.step("worker", "Compile a digit and execute it twice on the signed RAM").dependOn(&b.addRunArtifact(worker).step);
    const worker_check = b.addRunArtifact(worker);
    worker_check.expectStdOutMatch("results=1,0");
    worker_check.expectExitCode(0);
    smoke.dependOn(&worker_check.step);

    const reference = b.addObject(.{ .name = "atg", .root_module = mod });
    const docs = b.addInstallDirectory(.{
        .source_dir = reference.getEmittedDocs(),
        .install_dir = .prefix,
        .install_subdir = "docs",
    });
    b.step("api", "Generate the browsable Zig API in zig-out/docs").dependOn(&docs.step);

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
