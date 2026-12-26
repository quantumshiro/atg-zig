//! Closed obligations for a two-phase circuit, the exact polynomial
//! and two compressed schedules with large negative binary exponents.
const std = @import("std");
const atg = @import("atg");
const scale = atg.circuit.scale;
const Writer = std.Io.Writer;
const Allocator = std.mem.Allocator;

pub fn emit(a: Allocator, w: *Writer) !void {
    try w.writeAll(
        \\
        \\namespace CircuitReplay
        \\open AtgCheck.Route.Dyadic
        \\
    );
    const n = 1 << 100;
    const aux = 1 << 40;
    const count = 1 << 59;
    try schedule(w, "dual", .{ .log_j = 30, .log_s = 30 }, .{
        .c_bits = n / 4 - aux,
        .d_bits = n / 2,
        .e = &.{.{ .bits = n / 8 }},
        .f = &.{.{ .bits = n / 16, .count = 2 }},
        .aux_bits = &.{aux},
        .outputs = &.{
            .{ .phase = .A, .copy_aux = 0, .count = count, .rank_bits = n - 90_000 },
            .{ .phase = .B, .copy_aux = 0, .count = count },
        },
    });
    const b = 1 << 80;
    try schedule(w, "solo", .{ .log_j = 32, .log_s = 16, .only_b = .{ .num = 3, .den = 7 } }, .{
        .c_bits = b / 2 - (1 << 48),
        .d_bits = b / 2,
        .aux_bits = &.{1 << 48},
        .outputs = &.{.{ .phase = .B, .copy_aux = 0, .count = 1 << 32 }},
    });
    try tensor(a, w);
    try w.writeAll(
        \\#print axioms AtgCheck.Route.Dyadic.Digits.split_valid
        \\#print axioms AtgCheck.Route.Dyadic.Digits.realized
        \\#print axioms AtgCheck.Route.Dyadic.two
        \\#print axioms AtgCheck.Route.Dyadic.only
        \\#print axioms AtgCheck.Circuit.factors_exist
        \\#print axioms AtgCheck.Route.Space.Presentation.restored
        \\end CircuitReplay
        \\
    );
}

fn schedule(w: *Writer, name: []const u8, params: scale.Parameters, shape: scale.Format) !void {
    const r = try scale.inspect(params, shape);
    try r.verify(params, shape);
    const m = r.memory;
    const p = r.powers;
    try w.print("def {s} : Size := ⟨⟨{d},{d},{d},{d},{d}⟩,{d},{d},{d},{d},{d},", .{ name, params.log_j, params.log_s, p.a, p.e, r.followers, m.c, m.d, m.e, m.f, m.aux });
    try w.print("{d},{d},{d},{d},{d},", .{ r.payload_a, r.payload_b, shape.shared_bits, r.count_a, r.count_b });
    if (r.peak_rank_bits) |k| try w.print("some {d}⟩\n", .{k}) else try w.writeAll("none⟩\n");
    const x = params.only_b orelse params.m;
    try w.print("theorem {s}_valid : {s}.{s} ⟨{d},{d}⟩ := by decide +kernel\n", .{ name, name, if (params.only_b == null) "Two" else "One", x.num, x.den });
    try w.print("theorem {s}_loss : {s}.level.twice = {d} ∧ {s}.level.lambda = {d} := by decide +kernel\n", .{ name, name, r.loss_twice, name, p.lambda });
    try w.print("theorem {s}_cost : {s}.degree = {d} ∧ {s}.logMass = {d} ∧ 52*{s}.level.k = {d} := by decide +kernel\n", .{ name, name, r.degree, name, r.log_mass, name, r.exponents.gain });
    const d = p.split(m.c);
    try w.print("def {s}_digits : Digits := ⟨{d},{d},{d}⟩\n", .{ name, d.u, d.h, d.w });
    try w.print("theorem {s}_split : Digits.split {s}.C {s}.level.j {s}.level.lambda = {s}_digits := by decide +kernel\n", .{ name, name, name, name, name });
}

const Sink = struct {
    w: *Writer,
    first: bool = true,
    pub fn term(self: *Sink, entry: usize, vars: []const usize) !void {
        if (!self.first) try self.w.writeAll(",");
        self.first = false;
        try self.w.print("({d},[", .{entry});
        for (vars, 0..) |x, i| try self.w.print("{s}{d}", .{ if (i == 0) "" else ",", x });
        try self.w.writeAll("])");
    }
};

fn tensor(a: Allocator, w: *Writer) !void {
    const M = atg.Matrix(i64);
    const C = atg.circuit;
    var input = try M.init(a, 4, 1);
    defer input.deinit();
    var output = try M.init(a, 1, 4);
    defer output.deinit();
    var u = try M.init(a, 4, 1);
    defer u.deinit();
    var v = try M.init(a, 1, 4);
    defer v.deinit();
    var blocks: [16]i64 = undefined;
    for ([_][]i64{ input.data, output.data, u.data, v.data, &blocks }, 0..) |xs, k| {
        for (xs, 0..) |*x, i| x.* = @as(i64, @intCast((i + 2 * k) % 7)) - 3;
    }
    const p = C.Presentation(i64){
        .input = input,
        .output = output,
        .memory = .{ .e = &.{2}, .mu = &.{1}, .aux = &.{2} },
        .steps = &.{
            .{ .phase = .A, .copy_aux = 0, .blocks = blocks[0..8], .correction = .{ .u = u, .v = v } },
            .{ .phase = .B, .copy_aux = 0, .blocks = blocks[8..] },
        },
    };
    const splits = C.routed.Splits{ .e = &.{.{ .u = 1, .v = 2, .h = 1 }} };
    var q = try C.routed.Program.build(a, p, splits, .{});
    defer q.deinit();
    _ = try q.verify(a, p, splits, .{});
    var x = try q.tensor(i64, a, p, 0, 0, 4);
    defer x.deinit();
    var y = try p.evaluate(a);
    defer y.deinit();
    if (!x.eql(y)) return error.LimitMismatch;
    const z = try C.polynomial.assignment(i64, a, p);
    defer a.free(z);
    var evaluated = try C.polynomial.evaluate(i64, a, p, z, .{});
    defer evaluated.deinit();
    if (!x.eql(evaluated)) return error.PolynomialMismatch;
    try w.writeAll(
        \\def history (k : ℕ) : List (ℕ × List ℕ) :=
        \\  let x := k%4
        \\  let y := k/4%4
        \\  let z := k/16
        \\  let word := y%2*2+z%2
        \\  let a := 8 + (x/2+1)%2*4 + y%2*2 + x%2
        \\  let b := 24 + y/2*4 + z%2*2 + y%2
        \\  if y/2 = z/2 then
        \\    [(word,[x,16+y,20+x,b,4+z])] ++
        \\      (if x/2 = y/2 then [(word,[x,a,b,4+z])] else [])
        \\  else []
        \\def monomials : List (ℕ × List ℕ) := [
    );
    var sink = Sink{ .w = w };
    const counts = try C.polynomial.stream(a, p, .{}, &sink);
    try w.print("]\ntheorem expansion : monomials = (List.range {d}).flatMap history := by decide +kernel\n", .{counts.histories});
    try w.writeAll("def assignment : List ℤ := [");
    for (z, 0..) |value, i| try w.print("{s}{d}", .{ if (i == 0) "" else ",", value });
    try w.writeAll(
        \\]
        \\def entry (i : ℕ) : ℤ :=
        \\  (monomials.map fun m =>
        \\    if m.1 = i then (m.2.map fun k => assignment[k]!).prod else 0).sum
        \\
    );
    try w.print("theorem all_entries : (List.range 4).map entry = [{d},{d},{d},{d}] := by decide +kernel\n", .{ x.data[0], x.data[1], x.data[2], x.data[3] });
    try w.writeAll(
        \\abbrev Edge := ℕ × ℕ × ℕ × ℕ × ℤ × ℤ
        \\def edges (n : ℕ) : List Edge :=
        \\  let k := n/4
        \\  let j := n%4
        \\  let e := j/2
        \\  if k = 1 ∨ k = 2 then [(k,j,j,0,0,0)]
        \\  else (List.range 2).map fun a =>
        \\    let b := if k = 0 then (e+1)%2 else e
        \\    (k,j,2*e+a,1+4*b+2*a+j%2,0,0)
        \\def program : List Edge := [
    );
    var first = true;
    for (0..q.stages.len) |k| {
        for (0..q.dim) |j| {
            for (try q.column(k, j)) |v0| {
                const tag = if (v0.block) |b| b + 1 else 0;
                try w.print("{s}({d},{d},{d},{d},{d},{d})", .{ if (first) "" else ",", k, j, v0.row, tag, v0.exponent.controller, v0.exponent.follower });
                first = false;
            }
        }
    }
    try w.writeAll("]\ntheorem routed_columns : program = (List.range 16).flatMap edges := by decide +kernel\n");
}
