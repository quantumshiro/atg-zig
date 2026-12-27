//! Check the gapped physical stream, reconstructed from wires of the
//! signed compiler. Initial writes and inactive processor slots are present.
const std = @import("std");
const atg = @import("atg");

pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    const m = atg.ram.Machine{ .bits = 5, .capacity = 1, .steps = 4, .input = &.{3}, .code = &.{
        .{ .op = .load }, .{ .op = .sign }, .{ .op = .accept },
    } };
    const z = [_]u128{0} ** 4;
    const tag = atg.routing.Tag{ .height = 6, .width = 64 };
    var tr = (try m.execute(a, &z)).?;
    defer tr.deinit();
    var d = try atg.tag_cpu.inspectDelayed(a, m, &z, tr, tag, 2, .{ .gates = 2000000, .wires = 5000000, .incidences = 2000000 });
    defer d.deinit();
    const l = d.layout;
    const score = try d.network.weight(a, d.network.path);
    try w.writeAll(
        \\
        \\namespace DelayedCheck
        \\open AtgCheck.TagRoute.Gaps
        \\def physical : List (Row ℕ ℕ) := [
        \\
    );
    for (0..d.rows.len) |i| {
        const r = try d.record(i);
        try w.print("  ⟨{d},{d},{d},{},{}⟩{s}\n", .{ r.address, r.prior, r.written, r.gap, r.inactive, if (i + 1 < d.rows.len) "," else "]" });
    }
    try w.print(
        \\theorem delayed_memory : check start physical = true := by decide +kernel
        \\theorem gap_scan : scan start physical := (checks ..).mp delayed_memory
        \\theorem delayed_length : physical.length = {d} ∧ (physical.filter live).length = 14 := by decide +kernel
        \\theorem delayed_order : (physical.filter live).map (fun x => (x.address,x.prior,x.written)) = [(0,0,5),(0,5,5),(1,0,0),(1,0,0),(2,0,3),(2,3,3),(3,0,0),(3,0,0),(4,0,0),(4,0,0),(5,0,0),(5,0,0),(6,0,3),(6,3,3)] := by decide +kernel
        \\theorem delayed_calls : ({d}+{d}:ℕ) = {d} ∧ {d} * 2^6 * (2*64+6) = {d} := by decide +kernel
        \\theorem delayed_sign : ((if (3:ℕ)%2 = 1 then -1 else 1):ℤ) = {d} := by decide +kernel
        \\end DelayedCheck
        \\
    , .{ l.final, l.local_calls, l.lifted_calls, d.network.block.calls.len, d.network.block.calls.len, d.network.incidences, score });
}
