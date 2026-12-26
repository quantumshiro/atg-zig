# Tracking loads through a compression block

Equation (10.4) controls the load at each position, the mean at a base, the root mean square and the portion above a threshold. [dose.zig](../src/dose.zig) traces these quantities back to the original loads using a list of contributors for each output base.

```zig
const std = @import("std");
const atg = @import("atg");

test "one row represents both residual lanes" {
    const a = std.testing.allocator;
    var p = try atg.dose.Lists.init(a, .{
        .input_bases = 2, .input_lanes = 4,
        .output_bases = 1, .output_lanes = 2, .arity = 2,
    }, &.{ .{ .origin = 1 }, .{ .origin = 4, .shift = 1 } });
    defer p.deinit();
    const r = try atg.dose.inspect(a, p, &.{ 1, 3, 1, 1, 1, 1, 30, 1 }, &.{ 5, 31 }, 1, 3);
    try std.testing.expectEqual(1, r.multiple);
    try std.testing.expectEqual(22 * 22, r.output_tail);
    try std.testing.expectEqual(27 * 27, r.input_tail);
}
```

A slice reads `origin XOR (lane << shift)`. `Lists.then` composes two sets of slices, including repeated references and translations that consume different lane bits. `dose.corrections` builds the references to all AB fields and one CD field for each correction count. `dose.retained` uses each endpoint of the retained six-point supply. It reads a parallel run once. `dose.restored` follows the low-bit split into ports. Each trace owns its lists and values and has an `audit` method for the original `energy.Loads`.

For input loads $x_i\ge m$, the audit finds the least nonnegative **integer** $a$ such that $y_j\le a(m+\sum_k x_{i(j,k)})$. A list has length $b$, and $c$ counts the maximum number of uses of one input across the lists, including all lanes. At any $U\ge m$ the report checks

$$
\sum_j (y_j-a(1+b)U)_+^2 \le a^2 b c \sum_i(x_i-U)_+^2.
$$

It also checks the peak, the second moment and the largest sum per base using exact integers. The reported base sums must be divided by the corresponding lane counts for the means. These constants describe the given trace. Applying them uniformly to a growing family requires uniform bounds on list sizes, uses and local load factors.

[Incidences](../verify/AtgCheck/Incidences.lean) and [LoadTail](../verify/AtgCheck/LoadTail.lean) prove the estimates for all contributor systems satisfying those hypotheses. [Dosage](../verify/AtgCheck/Dosage.lean) proves the energy recurrence over any number of blocks.

[Six-point wiring](shrink.md) · [Fixed-degree ports](poincare.md) · [Documentation](README.md)
