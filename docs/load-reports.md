# Load reports in Section 10.7

[`atg.load_reports`](../src/load_reports.zig) turns a finite set of lane loads into the information needed to choose a single mixing transform across graph blocks. This is the first part of the public settings $\xi$ and local settings $\tau_i$ in the paper.

## A choice with 32 rejected candidates

The first eight lanes each carry four units. With the identity multiplier, every offset keeps all the work in one group. The next multiplier puts half the work in each of two groups.

```zig
const std = @import("std");
const atg = @import("atg");
const reports = atg.load_reports;

test "make a public choice, then check all private inputs" {
    const a = std.testing.allocator;
    const sparse = [_]usize{4} ** 8 ++ [_]usize{0} ** 24;
    const empty = [_]usize{0} ** 32;
    const g = atg.energy.Layout{ .bases = 2, .lanes = 32, .arcs = &.{
        .{ .from = 0, .to = 1, .shift = 0, .widths = &sparse },
        .{ .from = 1, .to = 0, .shift = 0, .widths = &empty },
    } };
    var arcs: [2]reports.Arc = undefined;
    const h = try reports.Header.from(g, 0, .{
        .reference = 64, .d = 2, .r = 8, .high = 32, .tight = true,
    }, &arcs);
    const cap = reports.Limits{
        .stripes = 32 * 31 * 2 * 8, .visits = 32 * 31 * 2 * 32, .fields = 64,
    };
    var tau = try reports.Local.generate(a, h, g, cap);
    defer tau.deinit();
    var xi = try tau.summarize(a, h, cap);
    defer xi.deinit();
    var choice = try tau.issue(a, h, cap, xi);
    defer choice.deinit();
    try std.testing.expectEqual(33, choice.report.tested);
    try std.testing.expectEqual(524288, choice.report.centered_times_h2);
    _ = try tau.verify(a, h, cap, xi, g, choice);
}
```

The header borrows the caller's public arcs. Assign a block number to each base with `h.block`. Numbers must be contiguous starting at zero and both endpoints of each arc must belong to the same block. Omitting this map selects a single block. The result can go directly to [`repack.compile`](repack.md).

## What gets checked

1. `generate` uses the private widths. It scans source lanes, assigns their destinations and reports the load sum and sum of squares per base, total width per arc and statistics for **every** candidate.
2. `summarize` uses just the header and reports. It checks incident totals, derives the dyadic group sizes, checks the moments and aggregates them per block. `issue` repeats these checks against the supplied global data and chooses the earliest passing candidate.
3. `verify` checks the public decision and reads the private data in destination order. It recomputes all stripes and all group moments, including those after the first success. It also runs [`lanes.audit`](lanes.md) on the resulting plan.

For $B$ bases, $L$ lanes, group size $t$ and total load $S$ at one base, the exceptional test on a stripe of load $s$ is $BRs>BS+\text{reference}$. Equality is allowed. Write $z_g$ for a group load. The public pass computes

$$
\sum_g (Lz_g-tS)^2 = L\left(L\sum_g z_g^2-tS^2\right).
$$

The implementation uses 512-bit intermediates and checks that the accepted deviation fits the 256-bit plan. The work limits count stripe records, lane visits per pass and input fields. For $m$ candidates, the stripe table has $mBR$ entries. This enumerates concrete reports and uses the fixed [shear advice](lanes.md). It does not sum over arbitrary reports.

## Proofs

[ReportMoment](../verify/AtgCheck/ReportMoment.lean) proves the identity on the actual high and low groups. [ReportSelect](../verify/AtgCheck/ReportSelect.lean) proves that the public test is equivalent to the two private bounds. A covering enumeration has a unique earliest pass under the smoothness and load hypotheses. [ReportInteger](../verify/AtgCheck/ReportInteger.lean) proves agreement of the natural and real scores for genuine records and characterizes the first passing list entry. [Generated checks](../tools/load_cases.zig) replay the example in Lean, including the equality case of the stripe test.

[Bounded tasks](tasks.md) · [Communication](rounds.md) · [Documentation](README.md)
