//! The JSON command-line front end uses only the public package API.
const std = @import("std");
const atg = @import("atg");
const A = std.mem.Allocator;
const ctl = atg.controller;
const max_input = 2 * 1024 * 1024;

const help =
    \\Usage: atg <command> <file.json | ->
    \\
    \\  price      Compute planar prices and an optional cut rank.
    \\  compress   Search and verify an exact contraction. Up to 16 bits.
    \\  eval       Evaluate a supplied source and show exact signed digits.
    \\  plan       Inspect settings and resource requirements before replay.
    \\  self       Generate all retained settings and replay self-application.
    \\  digit      Compile a retained digit and run it on the signed RAM.
    \\
    \\Use - to read JSON from stdin. Output is JSON. Inputs must fit in 2 MiB.
    \\Examples: atg price examples/json/triangle.json
    \\          atg compress examples/json/wire.json
    \\          atg digit examples/json/digit.json
    \\          atg eval examples/json/parity.json
    \\          atg plan examples/json/self.json
    \\          atg self examples/json/self.json
    \\
;

const Command = enum { price, compress, digit, plan, eval, self };

fn explain(err: anyerror) []const u8 {
    return switch (err) {
        error.UnknownCommand, error.InvalidArguments => help,
        error.SyntaxError, error.UnexpectedEndOfInput => "Invalid JSON. Check commas, quoting and closing brackets.",
        error.UnknownField => "Unknown JSON field. Check the example for this command.",
        error.MissingField, error.DuplicateField, error.UnexpectedToken, error.InvalidNumber => "Check required JSON fields, types and duplicate keys.",
        error.StreamTooLong => "The input exceeds the 2 MiB limit.",
        error.FileNotFound => "Check the input path or use - to read from stdin.",
        error.InvalidIndex, error.DuplicateIndex => "Site and wire indices start at zero. Check the index range and duplicates.",
        error.InvalidCoordinate => "Coordinate numbers run from zero to 2^(2*axes) minus one.",
        error.MissingSource => "The eval command needs a source array. See examples/json/parity.json.",
        error.UnexpectedSource => "Use eval to supply source bits. The self and plan commands use the controller image.",
        error.InvalidFrame => "Use a positive number of axes and expose two rail bits per axis.",
        error.InvalidEnumTag => "Select cover, words or tree for lowering.",
        error.InvalidSource => "A source pin must refer to a position in source.",
        error.InvalidGate => "Use up to three ids and exactly 2^arity entries from -1, 0, 1.",
        error.InvalidDimension => "Every label dimension must be positive.",
        error.TooManyIncidences => "A pin may occur once in the gates. Every other bit may occur twice.",
        error.InvalidShape => "Check dimensions, pin counts and the length of each table.",
        error.OutsideWindow => "Use a shift from -30E inclusive to 20E exclusive, where E is half the rail bit count.",
        error.CliLimit => "This input exceeds the CLI size limits. See docs/cli.md for the library API.",
        error.PinBudgetExceeded, error.ReceiptLimit, error.AssignmentLimit => "Use atg plan with the same input to check the required pins, receipts and assignments.",
        error.CellLimit, error.GateLimit, error.CandidateLimit, error.SettingLimit, error.WorkerLimit, error.GraphLimit, error.TruthLimit, error.PairLimit, error.ObservationLimit, error.OperationBudgetExceeded => "The computation exceeded its budget. Try a smaller input or adjust the limits in the library.",
        error.Overflow => "A value is outside the supported numeric range.",
        else => "See docs/cli.md for input formats and limits.",
    };
}

pub fn main(init: std.process.Init) u8 {
    run(init) catch |err| {
        std.debug.print("atg: {s}\n{s}\n", .{ @errorName(err), explain(err) });
        return 1;
    };
    return 0;
}

fn run(init: std.process.Init) !void {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    const stdout = std.Io.File.stdout();
    if (args.len == 1 or (args.len == 2 and (std.mem.eql(u8, args[1], "--help") or std.mem.eql(u8, args[1], "-h")))) {
        return stdout.writeStreamingAll(init.io, help);
    }
    if (args.len != 3) return error.InvalidArguments;
    const command = std.meta.stringToEnum(Command, args[1]) orelse return error.UnknownCommand;
    var buf: [8192]u8 = undefined;
    const raw = if (std.mem.eql(u8, args[2], "-")) blk: {
        var stdin = std.Io.File.stdin().readerStreaming(init.io, &buf);
        break :blk try stdin.interface.allocRemaining(a, .limited(max_input + 1));
    } else try std.Io.Dir.cwd().readFileAlloc(init.io, args[2], a, .limited(max_input + 1));
    if (raw.len > max_input) return error.StreamTooLong;
    const result = try calculate(init.gpa, command, raw);
    defer init.gpa.free(result);
    try stdout.writeStreamingAll(init.io, result);
    try stdout.writeStreamingAll(init.io, "\n");
}

const Price = struct {
    points: []const atg.Point,
    labels: []const atg.Label,
    cut: ?[]const usize = null,
};

const Gate = struct { ids: []const usize, data: []const i8 };

const Program = struct {
    bits: usize,
    pins: []const usize,
    gates: []const Gate,

    fn make(p: Program, a: A) !atg.program.Program {
        if (p.bits > 16 or p.gates.len > 512) return error.CliLimit;
        const gates = try a.alloc(atg.program.Gate, p.gates.len);
        for (gates, p.gates) |*g, v| g.* = try atg.program.Gate.init(v.ids, v.data);
        return .{ .bits = p.bits, .pins = p.pins, .gates = gates };
    }

    fn view(p: atg.program.Program, a: A) !Program {
        const gates = try a.alloc(Gate, p.gates.len);
        for (gates, p.gates) |*g, *v| g.* = .{ .ids = v.ids[0..v.arity], .data = v.data[0 .. @as(usize, 1) << v.arity] };
        return .{ .bits = p.bits, .pins = p.pins, .gates = gates };
    }
};

const Self = struct {
    graph: Program,
    selectors: []const i64,
    descriptors: []const i64,
    side_width: usize,
    pins: []const ctl.side.Pin,
    axes: usize,
    coordinate: usize = 0,
    lowering: ctl.auto.Lowering = .cover,
    source: ?[]const u1 = null,

    fn compile(d: Self, gpa: A, a: A, command: Command) !ctl.auto.Plan {
        const input = ctl.auto.Problem{ .rails = d.axes, .graph = try d.graph.make(a), .catalog = try catalog(a, d) };
        if (d.axes == 0 or d.axes > input.graph.bits / 2) return error.InvalidFrame;
        if (d.coordinate >= @as(usize, 1) << @intCast(2 * d.axes)) return error.InvalidCoordinate;
        if (command == .eval) {
            return ctl.auto.Plan.compile(gpa, .{
                .rails = input.rails,
                .graph = input.graph,
                .catalog = input.catalog,
                .settings = &.{},
                .source = d.source orelse return error.MissingSource,
            }, .{ .lowering = d.lowering });
        }
        if (d.source != null) return error.UnexpectedSource;
        return ctl.auto.Plan.compileFor(gpa, input, .{ .lowering = d.lowering });
    }

    fn entry(d: Self, result: ctl.model.Result) Entry {
        const i = d.coordinate;
        return .{ .coordinate = i, .zhat = result.zhat[i].digits.items, .reduced = result.reduced[i].digits.items, .high = result.high[i].digits.items, .low = result.low[i].digits.items };
    }
};

const Entry = struct {
    coordinate: usize,
    zhat: []const atg.wide.Digit,
    reduced: []const atg.wide.Digit,
    high: []const atg.wide.Digit,
    low: []const atg.wide.Digit,
};

fn catalog(a: A, d: anytype) !ctl.side.Catalog {
    return .{
        .selectors = try Digit.labels(a, d.selectors),
        .descriptors = try Digit.labels(a, d.descriptors),
        .pins = d.pins,
        .width = d.side_width,
    };
}

const Digit = struct {
    graph: Program,
    selectors: []const i64,
    descriptors: []const i64,
    side_width: usize,
    pins: []const ctl.side.Pin,
    source: []const u1,
    rails: []const u1,
    pair: ctl.side.Pair,
    setting: ctl.digit.Setting,

    fn labels(a: A, shifts: []const i64) ![]const ctl.side.Label {
        const values = try a.alloc(ctl.side.Label, shifts.len);
        const width: u8 = @intCast(std.math.log2_int_ceil(usize, @max(1, shifts.len)));
        for (values, shifts, 0..) |*label, shift, i| label.* = .{ .word = .{ .length = width, .value = i }, .exponent = shift };
        return values;
    }
};

fn parse(comptime T: type, a: A, raw: []const u8) !T {
    return std.json.parseFromSliceLeaky(T, a, raw, .{ .duplicate_field_behavior = .@"error" });
}

fn json(a: A, result: anytype) ![]u8 {
    return std.json.Stringify.valueAlloc(a, result, .{ .whitespace = .indent_2 });
}

fn calculate(gpa: A, command: Command, raw: []const u8) ![]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    switch (command) {
        .price => {
            const data = try parse(Price, a, raw);
            if (data.points.len > 256 or data.labels.len > 1024) return error.CliLimit;
            const t = atg.Target{ .sites = data.points.len, .labels = data.labels };
            const prices = try t.prices(gpa, data.points);
            const rank = if (data.cut) |left| try t.cutRank(left) else null;
            return json(gpa, .{ .prices = prices, .cut_rank = rank, .chi_upper = prices.chiUpper() });
        },
        .compress => {
            const data = try parse(Program, a, raw);
            const program = try data.make(a);
            var result = try atg.accelerator.search(gpa, program, .{});
            defer result.deinit();
            try result.verify(gpa, program);
            return json(gpa, .{ .verified = true, .operations_before = result.before, .operations_after = result.after, .trials = result.trials, .exponent = result.step.exponent, .program = try Program.view(result.step.program, a) });
        },
        .eval, .plan, .self => {
            const d = try parse(Self, a, raw);
            var generated = try d.compile(gpa, a, command);
            defer generated.deinit();
            if (command == .eval) {
                const source = d.source orelse return error.MissingSource;
                var result = try generated.evaluate(gpa, source, .{});
                defer result.deinit();
                try result.verify(gpa, try generated.model(source), .{});
                return json(gpa, .{
                    .comparison_verified = true,
                    .lowering = @tagName(d.lowering),
                    .settings = generated.settings.len,
                    .entry = d.entry(result),
                    .compilation = generated.stats,
                    .comparison = result.stats,
                });
            }
            if (command == .plan) {
                const b = ctl.auto.RunLimits{};
                const estimate = try generated.estimate(gpa, b.execution);
                return json(gpa, .{
                    .lowering = @tagName(d.lowering),
                    .settings = generated.settings.len,
                    .compilation = generated.stats,
                    .estimate = estimate,
                    .limits = .{ .pins = b.pins, .receipts = b.execution.receipts, .assignments = b.execution.assignments },
                    .within_limits = .{ .pins = estimate.layout.channels.per_factor <= b.pins, .receipts = estimate.receipts <= b.execution.receipts, .assignments = estimate.assignments <= b.execution.assignments },
                });
            }
            var run_report = try generated.checked(gpa, .{});
            defer run_report.deinit();
            const result = run_report.result;
            return json(gpa, .{
                .identity_verified = true,
                .entry = d.entry(result.comparison),
                .identity = @as(u1, @intFromBool(ctl.diagonal(d.coordinate, d.axes))),
                .z = result.z[d.coordinate].digits.items,
                .lowering = @tagName(d.lowering),
                .settings = generated.settings.len,
                .compilation = generated.stats,
                .layout = run_report.layout,
                .execution = result.stats,
                .comparison = result.comparison.stats,
            });
        },
        .digit => {
            const d = try parse(Digit, a, raw);
            if (d.rails.len == 0 or d.rails.len % 2 != 0) return error.InvalidShape;
            const model = ctl.model.Model{ .rails = d.rails.len / 2, .source = d.source, .graph = try d.graph.make(a), .settings = &.{}, .catalog = try catalog(a, d) };
            var worker = try ctl.digit.Worker.compile(gpa, model, d.setting, .{});
            defer worker.deinit();
            const answer = try worker.execute(gpa, d.pair, d.source, d.rails, .{});
            return json(gpa, .{ .value = answer, .matched = (try model.catalog.exponent(d.pair)) == d.setting.old, .live_pairs = worker.index.matches.len, .report_bits = worker.index.width(), .source_positions = worker.source_positions, .truth_entries = worker.entries, .kernel = @tagName(worker.kernel), .worker = worker.work() });
        },
    }
}

test "JSON rejects typos, invalid gates and oversized graphs" {
    const t = std.testing;
    try t.expectError(error.UnknownField, calculate(t.allocator, .price,
        \\{"points":[[0,0]],"labels":[],"cutt":[]}
    ));
    try t.expectError(error.InvalidGate, calculate(t.allocator, .compress,
        \\{"bits":2,"pins":[0],"gates":[{"ids":[1],"data":[1]}]}
    ));
    try t.expectError(error.CliLimit, calculate(t.allocator, .compress,
        \\{"bits":17,"pins":[],"gates":[]}
    ));
}

test "source and coordinate checks precede replay" {
    const t = std.testing;
    const base =
        \\{"axes":1,"graph":{"bits":2,"pins":[0,1],"gates":[]},"selectors":[0],"descriptors":[0],"side_width":0,"pins":[]
    ;
    try t.expectError(error.UnexpectedSource, calculate(t.allocator, .self, base ++ ",\"source\":[1]}"));
    try t.expectError(error.UnexpectedSource, calculate(t.allocator, .plan, base ++ ",\"source\":[]}"));
    try t.expectError(error.InvalidCoordinate, calculate(t.allocator, .eval, base ++ ",\"source\":[],\"coordinate\":4}"));
    try t.expectError(error.MissingSource, calculate(t.allocator, .eval, base ++ "}"));
}
