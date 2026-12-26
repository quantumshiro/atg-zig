//! Integer witnesses for the communication budget and the large-size threshold.
const std = @import("std");
const h = @import("atg").rounds;
pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    _ = a;
    const p = h.Assumptions{ .growth = 37, .fixed = 300, .logs = 2, .header_degree = 5, .replicas_power = 6 };
    const b = try p.minimum(11);
    const s = try p.calibrate(b);
    const r = try h.communication(100, .{ .numerator = 193, .shift = 1 }, &.{
        .{ .size = 128, .active = 80, .cuts = 31, .records = 1 }, .{ .size = 256, .active = 16, .cuts = 17, .records = 2 },
    });
    try w.print(
        \\
        \\namespace RoundCheck
        \\open AtgCheck.Halving.Scale
        \\theorem threshold : minimum 300 2 37 11 = {d} := by decide +kernel
        \\theorem room : {d} / span 37 = {d} ∧ 49*({d}/1000) = {d} := by decide +kernel
        \\theorem exponent : ceilingLog {d} 252 = {d} ∧ ceilingLog {d} 300 = {d} := by decide +kernel
        \\theorem cuts : {d}^100 * power (100*3) ≤ {d}^100 := by decide +kernel
        \\theorem exact_cuts : ({d}:ℝ) ≤ ({d}:ℝ)*(power 100:ℝ)^(-((3:ℕ):ℝ)/100) := by
        \\  simpa only [neg_div, Nat.cast_ofNat] using (shrink_iff (x:={d}) (y:={d}) (b:=100) (j:=3) (by decide : 0<(100:ℕ))).2 cuts
        \\theorem total : ({d}:ℝ) ≤ (193:ℝ)/power 1 + ({d}:ℝ)*(power 100:ℝ)^(-0.01:ℝ) :=
        \\  (with_active 100 {d} 193 1 {d}).mp (by decide +kernel)
        \\end RoundCheck
        \\
    , .{ b, b, s.rounds, b, s.remaining_high_log, b, s.padding_log, b, s.digit_log, r.cuts, r.size, r.cuts, r.size, r.cuts, r.size, r.messages, r.size, r.messages, r.size });
}
