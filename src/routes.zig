//! Weighted lengths on the exact paths of Figure 5 (§17.2).
//! Keep excess over the chord separately, even if 1 + η² rounds to 1.
const std = @import("std");
const math = std.math;
const finite = @import("algebra.zig").Ops(f64).check;
const Phase = @import("circuit.zig").Phase;

pub const Bits = struct {
    c: f64,
    d: f64,
    e: f64,
    f: f64,
    aux: f64,
    pub fn total(s: Bits) f64 {
        return s.c + s.d + s.e + s.f + s.aux;
    }
    pub fn half(s: Bits) Bits {
        return .{ .c = s.c / 2, .d = s.d / 2, .e = s.e / 2, .f = s.f / 2, .aux = s.aux };
    }
    fn validate(s: Bits) !void {
        inline for (std.meta.fields(Bits)) |field| {
            if (try finite(@field(s, field.name)) < 0) return error.InvalidParameter;
        }
    }
};

pub const Output = struct { phase: Phase, x: f64, bits: f64 };
pub const Result = struct {
    n: f64,
    eta_squared: f64,
    /// Excess terms in units of η².
    target_excess: f64,
    wire_excess: f64,
    gap: f64,
    required_gap: f64,
    full_memory_length: f64,
    weight: f64,
    wire_length: f64,
    b_a: f64,
    b_b: f64,
    pub fn afterSlabs(self: Result, overheads: []const f64) !f64 {
        var gap = self.gap;
        for (overheads) |h| {
            if (try finite(h) < 0) return error.InvalidParameter;
            gap -= h;
        }
        return finite(gap);
    }
};
pub const Vertex = struct { x: f64, y: f64 };
fn cluster(x: f64) Vertex {
    return .{ .x = x, .y = 1 - x };
}
/// y is specified in units of η. Rationalization avoids subtracting nearly
/// equal path lengths. Each path must advance monotonically from O to T.
pub fn excess(eta_squared: f64, points: []const Vertex) !f64 {
    if (try finite(eta_squared) < 0) return error.InvalidParameter;
    var last = Vertex{ .x = 0, .y = 0 };
    var total: f64 = 0;
    for (0..points.len + 1) |i| {
        const v = if (i < points.len) points[i] else Vertex{ .x = 1, .y = 0 };
        const dx = v.x - last.x;
        const dy = v.y - last.y;
        if (dx < 0 or (dx == 0 and dy != 0)) return error.InvalidPath;
        if (dx != 0) total += dy * dy / (math.hypot(dx, @sqrt(eta_squared) * dy) + dx);
        last = v;
    }
    return finite(total);
}

pub const Plan = struct {
    s: f64,
    delta: f64,
    bits: Bits,
    detour: Bits,
    /// Supply N-log₂(endpoint dimension) directly to avoid losing tiny gaps.
    endpoint_deficit: f64 = 0,
    outputs: []const Output,
    only_b: bool = false,

    pub fn evaluate(plan: Plan) !Result {
        try plan.bits.validate();
        try plan.detour.validate();
        const b = plan.bits;
        const d = plan.detour;
        if (d.c > b.c or d.d > b.d or d.e > b.e or d.f > b.f or d.aux != b.aux) return error.InvalidSplit;
        if (plan.only_b and (b.e != 0 or b.f != 0 or d.d != 0)) return error.InvalidSplit;
        const n = try finite(b.total());
        const s = try finite(plan.s);
        if (n < 1 or s <= 1 or try finite(plan.endpoint_deficit) < 0 or plan.endpoint_deficit > n) return error.InvalidParameter;
        const eta2 = math.pow(f64, s, -50) / n;
        if (eta2 == 0) return error.Underflow;
        const width = math.pow(f64, s, -3);
        const spacing = math.pow(f64, s, -9);
        const pa = cluster(1.0 / 3.0);
        const pb = cluster(2.0 / 3.0);
        const rx = pb.x - plan.delta;
        if (!plan.only_b and !(rx > pa.x + width and rx < pb.x)) return error.InvalidPath;
        const r = Vertex{ .x = rx, .y = rx / 2 };
        var last_a = pa;
        var first: f64 = pb.x;
        var previous: f64 = 0;
        var target: f64 = 0;
        var ba: f64 = 0;
        var bb: f64 = 0;
        if (@as(f64, @floatFromInt(plan.outputs.len)) > math.pow(f64, s, 5)) return error.TooManyOutputs;
        for (plan.outputs, 0..) |o, i| {
            if (o.phase == .A and (plan.only_b or bb != 0)) return error.InvalidPhase;
            const start = if (o.phase == .A) pa.x else pb.x;
            if (try finite(o.bits) < 1 or !(o.x >= start + spacing and o.x <= start + width - spacing and o.x >= previous + spacing and o.x > previous and o.x < 1)) return error.InvalidOutput;
            previous = o.x;
            if (i == 0) first = o.x;
            if (o.phase == .A) {
                last_a = cluster(o.x);
                ba += o.bits;
            } else bb += o.bits;
            target += 0.5 * o.bits * try excess(eta2, &.{cluster(o.x)});
        }
        if (ba + bb > n - plan.endpoint_deficit) return error.EndpointTooSmall;
        const full = if (plan.outputs.len == 0) 0 else try excess(eta2, &.{cluster(first)});
        const cpath = try excess(eta2, &.{pb});
        const wire = if (plan.only_b) (d.c + d.aux) * cpath else d.c * cpath +
            d.d * try excess(eta2, &.{r}) +
            d.e * try excess(eta2, &.{ pa, pb }) +
            d.f * try excess(eta2, &.{ pa, last_a, r }) +
            d.aux * try excess(eta2, &.{ pa, last_a, r, pb });
        return .{ .n = n, .eta_squared = eta2, .target_excess = try finite(target), .wire_excess = try finite(wire), .gap = try finite(eta2 * (target - wire) - plan.endpoint_deficit), .required_gap = math.pow(f64, s, -52), .weight = n - plan.endpoint_deficit + eta2 * target, .wire_length = n + eta2 * wire, .full_memory_length = n * (1 + eta2 * full), .b_a = ba, .b_b = bb };
    }
};

/// At most η on either boundary of the slab. The loss is relative to
/// its Nτ chord contribution. The caller supplies log₂(rank), or -∞ for zero.
pub fn slabOverhead(n: f64, s: f64, log_rank: f64) !f64 {
    if (try finite(n) < 1 or try finite(s) <= 1 or !(log_rank <= n)) return error.InvalidParameter;
    if (log_rank == -math.inf(f64)) return 0;
    const tau = math.pow(f64, s, -11);
    const eta2 = math.pow(f64, s, -50) / n;
    if (tau == 0 or eta2 == 0) return error.Underflow;
    const width = tau + 2 * @sqrt(eta2);
    const side_excess = eta2 / (math.hypot(tau / 3, @sqrt(eta2)) + tau / 3);
    const difference = 2 * n * side_excess + (log_rank - n) * tau / 3;
    return finite(@max(difference, 0) + width * math.log1p(@exp2(-@abs(difference) / width)) / math.ln2);
}
test "sub-ulp gaps in phase B and local correction sums" {
    const bits: Bits = .{ .c = 40000, .d = 60000, .e = 0, .f = 0, .aux = 1 };
    var detour = bits.half();
    detour.d = 0;
    const plan: Plan = .{ .bits = bits, .detour = detour, .only_b = true, .delta = 0, .s = 10, .outputs = &.{.{ .phase = .B, .x = 2.0 / 3.0 + 0.0005, .bits = 100000 }} };
    const result = try plan.evaluate();
    try std.testing.expectEqual(result.weight, result.wire_length);
    try std.testing.expect(result.gap > result.required_gap);
    const overhead = try slabOverhead(result.n, 10, result.n - 2000 * @log2(@as(f64, 10)));
    try std.testing.expect(try result.afterSlabs(&.{overhead}) > result.required_gap);
    try std.testing.expectEqual(0, try slabOverhead(100, 2, -math.inf(f64)));
}
test "two clusters, asymptotic coefficients and route savings" {
    const bits: Bits = .{ .c = 200000, .d = 500000, .e = 200000, .f = 100000, .aux = 1 };
    const plan: Plan = .{ .bits = bits, .detour = bits.half(), .s = 50, .delta = 0.025, .outputs = &.{ .{ .phase = .A, .x = 1.0 / 3.0 + 0.000001, .bits = 300000 }, .{ .phase = .B, .x = 2.0 / 3.0 + 0.000001, .bits = 700000 } } };
    const result = try plan.evaluate();
    try std.testing.expect(result.gap > result.required_gap);
    try std.testing.expectApproxEqAbs(@as(f64, 0.5), 0.5 * try excess(0, &.{cluster(1.0 / 3.0)}), 1e-14);
    try std.testing.expectApproxEqAbs(@as(f64, 0.125), 0.5 * try excess(0, &.{cluster(2.0 / 3.0)}), 1e-14);
    try std.testing.expectApproxEqRel(0.5 * result.b_a + 0.125 * result.b_b, result.target_excess, 0.00001);
}
