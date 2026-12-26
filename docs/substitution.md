# Weighted substitution at fixed precision

[Lemma 9.2](../src/substitute_wide.zig) controls the error from replacing many cut wires in one computation. Each block represents a group of copies of a motif. Its rows give the demand bit and the three coefficients from a [wire template](templates.md).

## A boundary case

Use $U=2$, $z=4$, $M=2$, $b=7/3$, $\delta=1/3$ and a single motif of weight 1. The low and high rates are 38 and 307. The exterior exponent −12 is the first one retained. The budget for either correction is $2/3$, so the single correction of weight 1 goes into its corresponding error. The total is zero even though all three parts are nonzero.

```zig
const std = @import("std");
const atg = @import("atg");
const sub = atg.substitution.wide;

test "weighted substitution" {
    const a = std.testing.allocator;
    const p = sub.Parameters{
        .u = 2, .level = 4, .extra = 2, .b = 7,
        .delta = 1, .max_fee = 3, .denominator = 3,
    };
    var row = sub.Row{ .one = false, .value = .{} };
    defer row.value.deinit(a);
    try row.value.low.add(a, .{ .m = 1, .exp = -40 }, false);
    try row.value.high.add(a, .{ .m = 1, .exp = 307 }, false);
    try row.value.z.append(a, row.value.low, true);
    try row.value.z.append(a, row.value.high, true);

    const terms = [_]sub.Term{.{
        .exterior = .{ .bits = 0, .pins = &.{}, .gates = &.{} },
        .exponent = -12,
        .blocks = &.{.{ .copies = 1, .fee = 3, .rows = &.{row} }},
    }};
    var out = try sub.evaluate(a, 0, &terms, p, .{});
    defer out.deinit();
    try std.testing.expectEqual(-52, out.low.data[0].valuation().?);
    try std.testing.expectEqual(295, out.high.data[0].valuation().?);
    var total = try out.total(a, 0);
    defer total.deinit(a);
    try std.testing.expectEqual(0, total.signum());
}
```

## What the evaluator checks

1. Supply the exterior program with output pins first. Its remaining pins index the block tables in order, most significant bit first. A block with no pins has one row. All inputs are borrowed.
2. Use the same positive denominator for `b`, `delta`, `max_fee` and each `fee`. The evaluator computes the ceilings of $(5b+1)q_*/\delta$ and $((L+M)b+3b+2)q_*/\delta$ using integer arithmetic, where $L$ is the first ceiling. It checks the identity and the denominator, size and divisibility bounds of each row.
3. The unsigned contraction counts paths **before cancellation**. Each output must have at most $2^{\lceil bU\rceil}$ paths across all terms. This rounded allowance also suffices in Lean. Each term may contain at most $\lfloor bU\rfloor$ copies in total.
4. Exterior exponents in $[-z-(b+2)U,z)$ enter the two-dimensional sum over correction weights. The two budgets are independent and inclusive. Smaller exponents go directly to the low error, larger ones to the high error. The evaluator verifies the combined bounds for every output.

`max_ops` counts exterior contraction operations and output/cut assignments. `max_states` limits live weight pairs per assignment. The bit cost of arithmetic depends on the number of nonzero digits. [Sparse dyadics](wide.md) use signed 64-bit exponents. Products of rates and widths must fit those exponents. The caller supplies the correspondence between the cut and the original program, along with the templates.

## Proofs

[SubstitutionPath](../verify/AtgCheck/SubstitutionPath.lean) proves both tail bounds for a fixed assignment. [SubstitutionSum](../verify/AtgCheck/SubstitutionSum.lean) sums arbitrary signed integer weights and obtains OpenAI’s `Near` at level z under the paper’s real-valued path budget. [SubstitutionDigits](../verify/AtgCheck/SubstitutionDigits.lean) proves a linear exponent bound for the retained expansion from the digit bounds on the templates. The evaluator only needs the coefficient identities and tail bounds. The exponent theorem additionally uses the supplied template expansions.

[Verification](verification.md) · [Documentation](README.md)
