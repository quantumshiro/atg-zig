//! Exact stopping rules, application of the public cap permutation,
//! and a short program accounting check against the §11 bounds.
const std = @import("std");
const atg = @import("atg");
const I = atg.islands;
const W = std.Io.Writer;

fn vector(w: *W, data: anytype) !void {
    try w.writeAll("![");
    for (data, 0..) |v, i| {
        if (i != 0) try w.writeByte(',');
        try w.print("{d}", .{v});
    }
    try w.writeByte(']');
}

pub fn emit(a: std.mem.Allocator, w: *W) !void {
    var scale = I.Scale{ .factors = 64, .pins = 3, .slots = 4, .copies = 2, .budget = 1001, .coefficient = 3, .first = 1 };
    const q = try scale.choose();
    scale.first = 129;
    const z = try scale.choose();
    const inputs = [_]u128{ 1, 7, 2, 4, 7, 3, 2, 6 };
    const f = try I.Layout.observe(&.{ &inputs, &.{ 2, 1, 0, 0, 0, 0, 0, 0 } });
    var placement = try f.assign(a, &inputs);
    defer placement.deinit();
    try placement.verify(a, f, &inputs);
    try w.print(
        \\
        \\namespace IslandCheck
        \\open AtgCheck.Islands AtgCheck.StageDescent.Deal
        \\def start := 3*(per 1001 16*16)
        \\theorem island_scale : (per 1001 16,start) = ({d},{d}) := by decide +kernel
        \\theorem island_one : (depth start 192 1,proxy 1001 192 1) = ({d},{d}) := by decide +kernel
        \\theorem island_late : (depth start 192 129,proxy 1001 192 129) = ({d},{d}) := by decide +kernel
        \\theorem island_final : start*2^{d} = {d}*2^depth start 192 129 := by decide +kernel
        \\theorem island_cells : (groups 3 32 7,width 3 32 7,limit 32 4) = ({d},{d},{d}) := by decide +kernel
        \\def work : Fin 8 → ℕ :=
    , .{ q.base, q.start, q.depth, q.proxy, z.depth, z.proxy, z.final.shift, z.final.numerator, f.cells, f.width, f.limit });
    try w.writeByte(' ');
    try vector(w, &inputs);
    var order: [8]usize = undefined;
    for (0..8) |i| order[i] = placement.slots[(i % f.cells) * f.width + i / f.cells].block;
    try w.writeAll("\ndef dealt : Fin 8 → Fin 8 := ");
    try vector(w, &order);
    try w.writeAll("\ndef weights : Fin 4 → ℕ := ");
    try vector(w, placement.loads);
    try w.writeAll(
        \\
        \\theorem island_bijection : ∀ i j, dealt i = dealt j → i = j := by decide +kernel
        \\theorem island_sorted : ∀ i j, i ≤ j → work (dealt i) ≥ work (dealt j) := by decide +kernel
        \\theorem island_stable : ∀ i j, i < j → work (dealt i) = work (dealt j) → dealt i < dealt j := by decide +kernel
        \\theorem island_order : dealt = order work := by
        \\  let e := Equiv.ofBijective dealt (Finite.injective_iff_bijective.mp (fun _ _ => island_bijection _ _))
        \\  have h : e = order work :=
        \\    (Tuple.eq_sort_iff (f:=fun i => OrderDual.toDual (work i))).mpr
        \\      ⟨fun {_ _} => island_sorted _ _, island_stable⟩
        \\  exact congrArg Equiv.toFun h
        \\theorem island_loads : ∀ j : Fin 4, weights j =
        \\    work (dealt (finProdFinEquiv ((0:Fin 2),j))) + work (dealt (finProdFinEquiv ((1:Fin 2),j))) := by decide +kernel
        \\theorem island_combined : ∀ j, weights j = combined (d:=2) (r:=4) work j := by
        \\  intro j
        \\  rw [island_loads,island_order,combined,Fin.sum_univ_two]
        \\  rfl
        \\
    );
    const g = atg.program.Gate;
    var r = try atg.tasks.replicas.compile(a, .{ .program = .{ .bits = 2, .pins = &.{1}, .gates = &.{ g.equal(1, 0), g.sign(0) } }, .copies = 8, .interval = 1, .shifts = &.{ 7, 0 } }, .{
        .plan = .{ .records = 8192, .open_bits = 128, .message_bits = 1024, .task_ports = 32, .task_work = 10000, .block_work = 50000, .key_bits = 512 },
        .lookup = .{ .key_bits = 512, .scratch_bits = 32, .operations = 2048 },
        .advice = .{ .rows = 4096, .vertices = 40960, .operations = 2000000 },
    });
    defer r.deinit();
    var p = try atg.task_packets.Program.compile(a, r.plan, .{ .log_h = 18, .padded = 1024, .exchanged = 6144, .visits = 1536 });
    defer p.deinit();
    const opt = I.accounting.Settings{ .c = 2, .multiple = 1, .procedure = 3 };
    const report = try I.accounting.measure(a, p, r.dictionary, opt);
    try report.verify(a, p, r.dictionary, opt, 1 << 26);
    try w.print(
        \\theorem island_moves : (8 + 2*8, 3+1+12*(1+3), 2*8*(6+2*45)) = ({d},{d},{d}) := by decide +kernel
        \\theorem island_cap : 12*((8+8)/2^18)+52+1536 = {d} := by decide +kernel
        \\theorem island_space : 2^18*(52+2)+8+8 = {d} := by decide +kernel
        \\theorem island_factor : factor 2 18 1 = {d} := by decide +kernel
        \\end IslandCheck
        \\
    , .{ report.endpoints, report.starts, report.visits, report.cap, try report.load(), try report.factor(opt) });
}
