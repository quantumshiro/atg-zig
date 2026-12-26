# Choosing a common shear

[`lanes.choose`](../src/lanes.zig) uses one change of coordinates for every base in the input. For a new lane $(g,l)$, it looks up the old lane $(Ag+B,l+Mg)$, using a nonzero high multiplier $A$, a high offset $B$ and a binary linear map $M$. The inverse also takes XOR translations to XOR translations. The method `Plan.fields` keeps a pair of endpoints for each original field, including fields cut at an exceptional base.

The search checks (10.5) and both acceptance bounds on the actual loads, with the fractions cleared. The report gives the number of inspected triples, the number of shear choices, the maximum absolute unnormalized character sum and the number of exceptional bases. The value `centered_times_h2` is the centered sum of squares multiplied by the **square of the original number of lanes per base**.

## Group sizes

At degree $d$ and $R=2^r$, put $t_v=2^{r-b_v}$. Start with the least $b_v$ such that $\mu_v\le2^{b_v}x$. An arc from $v$ to $w$ allows either endpoint to raise its exponent to the other exponent minus $\log_2(4d)$. [RelaxBound](../verify/AtgCheck/RelaxBound.lean) bounds the total number of successful updates by $r|V|$ and [LaneSlope](../verify/AtgCheck/LaneSlope.lean) proves that every completed scan gives the same sizes. `Report.relaxations` counts successful changes during the arc sweeps.

[SizeTotal](../verify/AtgCheck/SizeTotal.lean) sums a local inequality over the two ends of every edge. It gives $\sum_v 2^{b_v}\le6|V|$, which yields at most $6n/R$ groups. [BalancedLanes](../verify/AtgCheck/BalancedLanes.lean) combines the size selection with the two moment tests. [Displace](../verify/AtgCheck/Displace.lean) proves the translation rule for all old fields.

## Replay both tests

Set `.tight = true` to require the stronger simultaneous bounds below. The default keeps the paper's factors 4 and 8. `lanes.audit` reconstructs the field and list, checks the ordinal of the chosen triple and walks the **original** lanes using the inverse map. It checks each size reduction, both quadratic tests and the exceptional flags. It verifies the selected triple without retesting any earlier triples.

```zig
test "one transform for both ends of each arc" {
    const a = std.testing.allocator;
    const g = atg.energy.Layout{ .bases = 2, .lanes = 4, .arcs = &.{
        .{ .from = 0, .to = 1, .shift = 1, .widths = &.{ 2, 0, 1, 1 } },
        .{ .from = 1, .to = 0, .shift = 3, .widths = &.{ 1, 1, 1, 1 } },
    } };
    const p = atg.lanes.Parameters{
        .reference = 32, .r = 4, .d = 2, .high = 4, .tight = true,
    };
    var choice = try atg.lanes.choose(a, g, 1, p);
    defer choice.deinit();
    const checked = try atg.lanes.audit(a, g, 1, p, choice);
    try std.testing.expectEqual(24, checked.sum);
    try std.testing.expectEqual(2, checked.groups);
}
```

Write $H_0$ for the high order, $V$ for the set of bases and $E$ for the sum of squared loads divided by the number of low coordinates. For each triple let $P$ be the sum of the squared deviations of slice sums after averaging over low coordinates. Let $Q$ be the sum of the squared group deviations averaged over low coordinates. [AverageMix](../verify/AtgCheck/AverageMix.lean) proves $\mathbb E P\le E$ and $\mathbb E Q\le2E$. At least one triple satisfies $2P+Q\le4E$. Each exceptional base contributes at least $(H_0 x/R)^2$ to $P$. With (10.5), [Exceptional.choice](../verify/AtgCheck/Exceptional.lean) therefore gives both

$$
H_0\,\#\{\text{exceptional bases}\}\le 2 |V| D^2 R^2,\qquad
\sum_{v,G}(S_G-t_v\mu_v)^2 \le 4\sum_{v,i}\ell_{vi}^2.
$$

The proof allows any finite list satisfying the character bound and every grouping with the prescribed sizes. [HighGrid](../verify/AtgCheck/HighGrid.lean) constructs the groups from divisions by $R$ and $t_v$. [CosetMean](../verify/AtgCheck/CosetMean.lean) bounds the average group load at a nonexceptional new base by $2Rx$.

## Build the list independently

```zig
const std = @import("std");
const atg = @import("atg");

test "common shear list for eight bits" {
    const a = std.testing.allocator;
    var list = try atg.lanes.bias.Advice.init(a, 256, 2);
    defer list.deinit();
    try list.check(a);
    try std.testing.expectEqual(22, list.count());
    try std.testing.expectEqual(10, list.peak);
    try std.testing.expectEqual(0, try list.get(0));
}
```

The first argument after the allocator is the size $2^h$ of the larger binary field. The high part embeds additively into that field and the low part is a quotient. For a trivial low part the only shear is zero. Repeated list entries are allowed. Select a uniform index to obtain the distribution in (10.6).

For $R\ge 2$ the list has at most $\min(2^h,6R^2(h+1))$ entries. When the complete field is shorter, `Advice` represents it implicitly. Otherwise, [`bias.zig`](../src/bias.zig) constructs a list deterministically. For each nonzero mask $u$ put $s_u(c)=(-1)^{u\cdot c}$. The two weights after a prefix $L$ are the integers

$$
W_u^\pm=\prod_{c\in L}(2R\pm s_u(c)).
$$

Choose each bit of the next entry, starting with the least significant bit. The masks with highest set bit at that position can all be flipped together. Choose the sign making their contribution to $\sum_u (W_u^+-W_u^-)s_u(c)$ nonpositive. The implementation stores the weights in arrays of 64-bit limbs. It stops on any prefix with $R\max_{u\ne 0}|\sum_{c\in L}s_u(c)|\le |L|$. An independent Walsh–Hadamard transform of the histogram checks the result in $O(h2^h)$ integer operations. The short list reduces the number of shear choices. Producing the weights still requires space for the nonzero masks.

## What Lean checks

- [The length bound](../verify/AtgCheck/BiasBound.lean) uses an exponential estimate on both weights. [HighestMask](../verify/AtgCheck/HighestMask.lean) and [ConstructBias](../verify/AtgCheck/ConstructBias.lean) prove that the bit choice controls the sum of weights up to that length.
- [PackedBias](../verify/AtgCheck/PackedBias.lean) proves the packed integer test sufficient for the vector-space condition. The generated example checks all 255 nonzero masks for the 22 entries returned by Zig, by kernel reduction. The negative suite reduces the claimed bound from 10 to 9.
- [ShearList](../verify/AtgCheck/ShearList.lean) proves (10.6) from any passing nonempty list. Multiplication by a nonzero high difference followed by the low projection is onto, so pulling back a nontrivial character preserves nontriviality.
- [MixedRows](../verify/AtgCheck/MixedRows.lean) proves the normalized two-row inequality using orthogonality, Parseval and Cauchy–Schwarz.

The theorems use mathematical fields and integer tests. The Zig polynomial search, limb arithmetic and machine-level butterfly loops have separate executable tests.

[Load tracking](dose.md) · [Fixed-degree graphs](poincare.md) · [Documentation](README.md)
