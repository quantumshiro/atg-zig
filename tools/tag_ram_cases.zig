//! Actual stable addresses, instruction history and physical size.
const std = @import("std");
const atg = @import("atg");
const Writer = std.Io.Writer;

fn vector(w: *Writer, xs: anytype) !void {
    try w.writeAll("![");
    for (xs, 0..) |item, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{d}", .{item});
    }
    try w.writeByte(']');
}
pub fn emit(a: std.mem.Allocator, w: *Writer) !void {
    const tag = atg.routing.Tag{ .height = 4, .width = 5 };
    const shape = atg.tag_sort.Shape{ .tag = tag, .count = 6, .key = 2, .payload = 0 };
    const keys = [_]usize{ 2, 0, 2, 1, 0, 1 };
    var x: [12]u1 = undefined;
    for (keys, 0..) |v, i| try atg.tag_sort.encode(x[i * 2 ..][0..2], v);
    var q = try atg.tag_sort.Trace.issue(a, shape, &x, 100000);
    defer q.deinit();
    try q.check(a, shape, &x, 100000);
    try w.writeAll(
        \\
        \\namespace TagRamCheck
        \\open AtgCheck.Tag AtgCheck.Tag.Cost
        \\def input : Fin 16 → ℕ := ![2,0,2,1,0,1,4,4,4,4,4,4,4,4,4,4]
        \\def addresses : Fin 16 → Fin 16 :=
    );
    try w.writeByte(' ');
    try vector(w, q.addresses);
    var out: [16]usize = @splat(4);
    for (0..6) |i| out[i] = 2 * @as(usize, q.output[2 * i]) + q.output[2 * i + 1];
    try w.writeAll("\ndef sorted : Fin 16 → ℕ := ");
    try vector(w, &out);
    try w.writeAll(
        \\
        \\theorem tag_distinct : ∀ i j, addresses i = addresses j → i = j := by decide +kernel
        \\theorem tag_data : ∀ i, sorted i = input (addresses i) := by decide +kernel
        \\theorem tag_monotone : ∀ i j, i ≤ j → sorted i ≤ sorted j := by decide +kernel
        \\theorem tag_tie : ∀ i j, i < j → sorted i = sorted j → addresses i < addresses j := by decide +kernel
        \\theorem tag_canonical : (addresses,sorted) = ordered input :=
        \\  (ordered_iff _ _).mp ⟨⟨Finite.injective_iff_bijective.mp (fun {_ _} => tag_distinct _ _),tag_data⟩,
        \\    fun {_ _} => tag_monotone _ _,tag_tie⟩
        \\
    );
    const m = atg.ram.Machine{ .bits = 5, .capacity = 1, .steps = 3, .input = &.{1}, .code = &.{ .{ .op = .load }, .{ .op = .sign }, .{ .op = .accept } } };
    const guesses = [_]u128{ 0, 0, 0 };
    var proof = (try atg.tag_ram.execute(a, m, &guesses, tag, 300000)).?;
    defer proof.deinit();
    const sign = try proof.check(a, m, &guesses, tag, 300000);
    const size = try atg.tag_cpu.Size.count(a, m, tag);
    var net = try atg.tag_cpu.compile(a, m, &guesses, proof.trace, tag, .{ .wires = 1000000, .gates = 500000, .incidences = 300000 });
    defer net.deinit();
    try size.check(net);
    const score = try net.weight(a, net.path);
    try w.print(
        \\def p : Processor := ⟨5,3,1,3⟩
        \\def routing := p.device 4 5 7
        \\theorem tag_steps : (decoder 5, step 5 3, p.count) = ({d},{d},{d}) := by decide +kernel
        \\theorem tag_calls : (routing.r, routing.fields, routing.fields*routing.calls) = ({d},{d},{d}) := by decide +kernel
        \\theorem tag_gates : p.clock + p.adjacent + routing.gates p = {d} := by decide +kernel
        \\theorem tag_ports : routing.ports = {d} ∧ p.pins = {d} := by decide +kernel
        \\theorem tag_bound : routing.total p ≤ 6+5000*p.space 4*5*2^9*(1+p.levels) := by
        \\  have h : p.Suitable 4 5 2 := by constructor <;> decide +kernel
        \\  have e : p.height 4 = 4+1 := by decide +kernel
        \\  have hplan : AtgCheck.Column.Plan 4 (p.height 4) (AtgCheck.Column.node 16 2 AtgCheck.Column.leaf) := by
        \\    rw [e]
        \\    exact AtgCheck.Column.Plan.lift (h:=4) (a:=1) .base (by decide) (by decide) (.inl rfl)
        \\  have size := h.cost hplan
        \\  rw [show (AtgCheck.Column.node 16 2 AtgCheck.Column.leaf).calls = 7 from rfl] at size
        \\  exact size
        \\theorem tag_sign : ((if (1:ℕ) % 2 = 1 then -1 else 1):ℤ) = {d} ∧ ({d}:ℤ) = -1 := by decide +kernel
        \\theorem tag_reads : ([(0,5),(1,0),(6,1),(2,3),(3,0),(4,0),(5,0)] : List (ℕ × ℕ)) =
        \\    [
    , .{ size.decode, size.step, proof.order.layout.shape.count, proof.order.layout.index_bits, proof.order.layout.fields, net.block.calls.len, net.block.hardware.gates.len, net.incidences, net.block.hardware.pins.len, sign, score });
    for (proof.trace.accesses, 0..) |e, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("({d},{d})", .{ e.address, e.before });
    }
    try w.writeAll("] := by decide +kernel\nend TagRamCheck\n");
}
