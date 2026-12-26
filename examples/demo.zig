const std = @import("std");
const atg = @import("atg");

pub fn main(init: std.process.Init) !void {
    const a = init.gpa;
    var buf: [2048]u8 = undefined;
    var stream = std.Io.File.Writer.init(.stdout(), init.io, &buf);
    const out = &stream.interface;
    const xs = &[_]atg.Point{ .{ 0, 0 }, .{ 1, 0 }, .{ 0.5, @sqrt(3.0) / 2.0 } };
    const target = atg.Target{ .sites = 3, .labels = &.{.{ .sites = &.{ 0, 1, 2 }, .dim = 2 }} };
    const p = try target.prices(a, xs);
    const by_cuts = try atg.gaussian.planar(a, xs, atg.gaussian.SharedCuts{ .target = target }, .cut);
    try out.print("§1   unit triangle  Δ = {d:.6}   w = {d:.6}   Gaussian integral = {d:.6}\n", .{ p.width, p.weight, by_cuts });

    var y = try target.dense(i64, a);
    defer y.deinit();
    var z = try y.clone(a);
    defer z.deinit();
    var g = try atg.Tensor(i64).init(a, y.dims);
    defer g.deinit();
    g.data[0] = 16;
    z.data[0] -= 16;
    const report = try atg.bounds.audit(i64, a, target, z, g, .{ .b = 0, .q = 4 });
    const cut = &[_]usize{0};
    const r = try target.cutRank(cut);
    try out.print("§2   cut 0 | 1,2    rank(Y) = {d}   rank(Z) = {d}   lower bound = {d:.6}\n", .{ r, try z.cutRank(a, cut), try report.rankBound(r) });
    try out.print("§8   Z ≡ Y mod 16   ε = {d:.6}   P(Z) ≥ {d:.6}\n", .{ report.epsilon, try (try report.budget()).geometric(p) });

    const network = atg.program.Program{ .bits = 6, .pins = &.{ 4, 1 }, .gates = &.{ .equal(4, 2), .equal(2, 1), .equal(0, 0), .pin(3, 1) } };
    var plan = try atg.compress.Plan.init(a, network);
    defer plan.deinit();
    try plan.verify(a);
    var value = try atg.compress.finish(a, plan, 1);
    defer value.deinit();
    try out.print("Auto    {d} eliminations   {d} residual bits   {d} ≤ {d} summands   T[0,0] = {d} * 2^{d}\n", .{ plan.steps.len - 1, plan.residual(), plan.work.summands, try atg.compress.Work.upper(network), value.data[0].m, value.data[0].exp });
    var optimized = try atg.accelerator.search(a, network, .{});
    defer optimized.deinit();
    try optimized.verify(a, network);
    try out.print("§9.1   contraction op bound {d} -> {d}   orders tried = {d}   exponent = {d}\n", .{ optimized.before, optimized.after, optimized.trials, optimized.step.exponent });
    try checkedCompression(a, out);
    try checkIntegratedExamples(a, out);

    var c = try atg.code.Code.generate(a, &.{ .cyclic(2), .cyclic(4) }, &.{ 1, 1 }, &.{ 0, 0 }, 4);
    defer c.deinit();
    var digits = try c.digits(a, &.{ 0, 1 });
    defer digits.deinit();
    try out.print("App. A   parity code   digit sizes = {any}   value = {d:.6}\n", .{ digits.radices, try c.value(a, xs[0..2], .cut) });
    const pair = try atg.exterior.rankOnePair(1, 0, 0, 1);
    try out.print("App. B   rank one     M₁ = {d:.6}   F = {d:.6} nats\n", .{ pair.maximum, pair.limit });
    try out.flush();
}

fn checkIntegratedExamples(a: std.mem.Allocator, out: *std.Io.Writer) !void {
    // Keep the leading identity. Two smaller descriptions have exponents
    // outside the retained interval, so they become the two signed errors.
    const D = atg.Dyadic;
    const s = atg.stage.Stage{ .factors = 1, .pins_per_factor = 2, .block = .{ .hardware = .{ .bits = 3, .pins = &.{ 0, 1 }, .gates = &.{ .equal(0, 2), .equal(2, 1) } } } };
    const terms = [_]atg.stage.Descriptor{
        .{ .exponent = 0, .order = &.{0}, .settings = &.{} },
        .{ .exponent = 20, .order = &.{0}, .settings = &.{} },
        .{ .exponent = -23, .order = &.{0}, .settings = &.{} },
    };
    var wire = try atg.Tensor(atg.modular.Triple).fromSlice(a, &.{ 2, 2 }, &.{ .{ .z = .one }, .zero, .zero, .{ .z = .one } });
    defer wire.deinit();
    const layer = atg.pipeline.Layer{
        .hardware = s,
        .descriptors = &terms,
        .cuts = &.{.{ .bit = 2, .block = .{ .weight = 1, .entries = wire } }},
        .limits = .{ .window = .{ .level = 20, .bottom = -20, .low_rate = 1, .high_rate = 1 }, .low_cap = 0, .high_cap = 0, .path_bits = 4 },
    };
    var initial = try s.evaluate(a, &terms);
    defer initial.deinit();
    var id = try atg.rails.identity(a, 1);
    defer id.deinit();
    var z = try id.scale(a, D.pow2(1));
    defer z.deinit();
    var c = try z.sub(a, initial);
    defer c.deinit();
    var terminal = layer;
    terminal.descriptors = terms[0..1];
    terminal.cuts = &.{};
    var result = try atg.pipeline.run(a, 1, z, c, &.{ layer, terminal });
    defer result.deinit();
    const first = result.recovery.components.data[0];
    try out.print("§9–15   recovered I[0,0] = {d}   G = 2^{d}   L = 2^{d}\n", .{ (try first.total()).m, first.high.exp, first.low.exp });

    var eye = try atg.Matrix(i64).identity(a, 4);
    defer eye.deinit();
    const p = atg.circuit.Presentation(i64){
        .memory = .{ .aux = &.{ 2, 2 } },
        .input = eye,
        .output = eye,
        .steps = &.{
            .{ .phase = .A, .copy_aux = 0, .blocks = eye.data },
            .{ .phase = .B, .copy_aux = 1, .blocks = eye.data },
        },
    };
    const report = try atg.circuit.audit(i64, a, p, 1, 64);
    try out.print("§17   {d} paths   {d} entries   matches (17.1) = {}\n", .{ report.paths, report.entries, report.target_matches });
}

fn checkedCompression(a: std.mem.Allocator, out: *std.Io.Writer) !void {
    const samples = atg.accelerator.Samples{ .k = 1, .gap = 0.5, .flat_corners = .{ .n = 2, .data = &.{ 0, 1, 1, 0 } }, .samples = &.{.{ .n = 4, .data = &.{ 0, 1, 1, 2, 1, 0, 2, 1, 1, 2, 0, 1, 2, 1, 1, 0 } }} };
    const p = atg.program.Program{ .bits = 4, .pins = &.{ 2, 3 }, .gates = &.{ .pin(0, 0), .pin(1, 0), .pin(0, 0), .pin(1, 0), .equal(2, 3) } };
    const c = atg.certified;
    const terms = [_]c.Term{ .{ .program = p }, .{ .program = c.ones }, .{ .program = c.identity, .exponent = 1000 }, .{ .program = c.ones, .exponent = -1001 } };
    const options = [_]atg.rewire.Options{ .{ .samples = samples, .sites = &.{ 0, 1, 1, 0, 2 } }, .{ .samples = samples, .sites = &.{} }, .{ .samples = samples, .sites = &.{0} }, .{ .samples = samples, .sites = &.{} } };
    const b = try c.Budget.theorem(1, 1, 0, 0);
    var report = try atg.controller.run(a, &terms, &options, b, 16);
    defer report.deinit();
    const err = report.witness.errors[0];
    const step = report.plans[0].changes[0];
    try out.print("§9.1   kept {d}/{d} terms   C rectangles = {d}   G[0,0] = 2^{d}   L[0,0] = 2^{d}\n", .{ report.selectors - 1, terms.len, report.witness.correction.len, err.high.digits.items[0].exp, err.low.digits.items[0].exp });
    try out.print("§10–15   external wires {d} -> {d}   self-copy {d} words   {d} selectors   Z = I + F verified\n", .{ step.external_before, step.external_after, atg.controller.words, report.selectors });
}
