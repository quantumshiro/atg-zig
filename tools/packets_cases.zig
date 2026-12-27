//! Recompute the packet shape with OpenAI's Batcher network.
const std = @import("std");
const atg = @import("atg");
const packets = atg.task_packets;

pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    const g = atg.program.Gate;
    const base = atg.program.Program{ .bits = 2, .pins = &.{1}, .gates = &.{ g.equal(1, 0), g.sign(0) } };
    var r = try atg.tasks.replicas.compile(a, .{ .program = base, .copies = 8, .interval = 1, .shifts = &.{ 7, 0 } }, .{
        .plan = .{ .records = 8192, .open_bits = 128, .message_bits = 1024, .task_ports = 32, .task_work = 10000, .block_work = 50000, .key_bits = 512 },
        .lookup = .{ .key_bits = 512, .scratch_bits = 32, .operations = 2048 },
        .advice = .{ .rows = 4096, .vertices = 40960, .operations = 2000000 },
    });
    defer r.deinit();
    var p = try packets.Program.compile(a, r.plan, .{ .log_h = 18, .padded = 65536, .exchanged = 1000000, .visits = 1000000 });
    defer p.deinit();
    const data = [_]u1{ 1, 0, 0, 1, 0, 1, 0, 0 };
    var v = try packets.issue(a, p, r.dictionary, &data, &data);
    defer v.deinit();
    const sign = try v.check(a, p, r.dictionary, &data, &data);
    try w.writeAll(
        \\
        \\namespace PacketCheck
        \\open AtgCheck.Packets OAI.NumberTheory.Transcendence
        \\def width (n : ℕ) := 2*(Nat.log 2 n + 1)+5
        \\def b (n : ℕ) := length (2^18) (width n)
        \\def a (n : ℕ) := height n (b n)
        \\def calls (n : ℕ) := 2^a n*(6+2*(Batcher.layers (a n+b n)).length)
        \\def crossed (t k : ℕ) := ((List.range 8).filter fun i =>
        \\  (8*k+i*(k+2))/t ≠ (8*k+i*(k+2)+k+1)/t).length
        \\
    );
    for (p.workers, 0..) |q, i| {
        const k = q.cap.keys / 8;
        const s = q.size;
        try w.print(
            \\def n{d} : ℕ := 16*{d}+17
            \\theorem packet_rows{d} : n{d} = {d} := by decide +kernel
            \\theorem packet_shape{d} : (width n{d}, 2^b n{d}, 2^a n{d}) = ({d},{d},{d}) := by decide +kernel
            \\theorem packet_key{d} : keyBits 18 (a n{d}) (b n{d}) (width n{d}) = {d} := by decide +kernel
            \\theorem packet_sort{d} : ((Batcher.layers (a n{d}+b n{d})).length,calls n{d}) = ({d},{d}) := by decide +kernel
            \\def cross{d} := crossed (2^b n{d}) {d}
            \\
        , .{ i, k, i, i, s.rows, i, i, i, i, s.bits, s.packet, s.grid.tiles, i, i, i, i, s.table_key, i, i, i, i, s.grid.layers, s.visits, i, i, k });
    }
    try w.print(
        \\theorem packet_visits : calls n0 + calls n1 = {d} := by decide +kernel
        \\theorem packet_windows : cross0 + cross1 = {d} := by decide +kernel
        \\theorem packet_product : (([1,0,0,1,0,1,0,0] : List ℕ).reverse.map fun x => (-1:ℤ)^x).prod = {d} := by decide +kernel
        \\theorem packet_replies : ([1,1,1,1,1,1,1,1] ++ ([1,0,0,1,0,1,0,0] : List ℕ).reverse.map fun x => (-1:ℤ)^x) = [
    , .{ p.report.visits, v.crossing_queries, sign });
    for (v.answers, 0..) |x, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{d}", .{x});
    }
    try w.writeAll("] := by decide +kernel\nend PacketCheck\n");
}
