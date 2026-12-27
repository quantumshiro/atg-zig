# Local distance probes

[Section 12](../src/probe.zig) starts with a permutation and a proposed distance for every data pair and every signed tile pair. It chooses disjoint chains of tiles with the same large positive component. A new probe caps the end-to-end displacement of each chain at one. If the post-installation distances pass the local tests, at least one marked component on most of these chains must shrink substantially.

Theorem 12.1 measures the gain by $s \mathcal D_f(y,x)/2 - P$. Here $P$ is the padding charge for the new probes. The theorem requires the paper's hypotheses on flats, sufficiently large scales, a positive lower limit of the excess, and consistency of the initial and updated arrays. You can compute the expression on finite arrays at any supported scale, including small examples where the theorem gives no guarantee.

## Run a finite experiment

A grid entry stores the numerator of a distance over $g^2$. The first $2^g$ entries are data distances. The rest are in word order, then stage order, then $+e_1,-e_1,+e_2,-e_2,\ldots$. A permutation maps **input index to output index**. The scale defaults to $s=1$.

```zig
const std = @import("std");
const probes = @import("atg").potential.probes;

test "choose and price chains of 128 tiles" {
    const a = std.testing.allocator;
    // g, k, W, M, Wp₀
    const grid = try probes.Grid.init(7, 1, 1, 8, 2);
    var permutation: [128]usize = undefined;
    for (&permutation, 0..) |*x, i| x.* = 127 - i;
    var e = try probes.Experiment.init(a, grid, .small, .{}, &permutation);
    defer e.deinit(a);
    try e.verifySamplers(a);

    const x = try a.alloc(u128, grid.count);
    defer a.free(x);
    const y = try a.alloc(u128, grid.count);
    defer a.free(y);
    @memset(x[0..grid.n], 0);
    @memset(y[0..grid.n], 0);
    @memset(x[grid.n..], grid.pivot + grid.step);
    @memset(y[grid.n..], grid.pivot);

    const report = try e.inspect(a, .{}, x, y);
    try std.testing.expectEqual(19, report.probes);
    try std.testing.expectEqual(19, report.halved);
    try std.testing.expect(report.value.margin.num > 0);
}
```

This example exercises packing and pricing. The chosen distances have no certificate of local consistency. Use `e.select(a, s, x)` to inspect the individual records, and release the result with `defer selection.deinit(a)`. The [integer evaluator](../src/probe_exact.zig) keeps an unreduced signed numerator and positive denominator for each scalar. Compare with `Ratio.order`, and reserve `toFloat` for display. The [floating interface](../src/potential.zig) also accepts arrays off the grid.

## Layout and advice

For a requested permutation, [compile the switch settings](pipeline.md#from-tags-to-switches) with `potential.probes.switches.Network.compile`. Call `Network.complete` on an existing sparse route.

| API | Purpose |
|---|---|
| [`Blueprint.init(g, W)`](../src/probe_plan.zig) | Compute $D=2^{\lfloor g/(9\cdot2^W)\rfloor}$ in logarithmic form. `counts(j)` gives the exact base-two exponents of group count, group width and total slots in stage $j$. |
| `Plan.init(a, g, W, .paper)` | Build all $18(2^W-1)+1$ stage descriptors. The wiring includes padded slots. `start`, `next`, `previous` and `finish` query the fixed identifications. |
| [`Route.init` and `Route.partial`](../src/probe_route.zig) | Allocate tiles and check full permutations or sparse records. `validateAll` checks the bijection, both endpoint allocations, every cable and the final destinations. |
| [`colors.Advice.init`](../src/probe_colors.zig) | Check $D^4$ hardwired strings, including the heavy-row bound for every forbidden set. `cyclic` supplies valid periodic strings for every materializable radix. |
| [`sampler.Pruned.init`](../src/probe_joins.zig) | Remove targets of high incidence from ordered neighbor lists. `Graph.covers` checks the exact hitting condition, potentially with exponential preprocessing. `Joins.verify` uses the threshold from the proof. |
| [`pack.select`](../src/probe_pack.zig) | Form a maximal set of tile-disjoint chains. Complete groups use queues. Sparse groups search the supplied port order. `Packing.verify` checks disjointness, marks, joins and maximality. |

For $D=1$, `.small` uses one group of width $2^g$ at each stage and puts the entire permutation in the middle stage. It keeps the same number of moves, avoiding the geometric growth of unused padding. This shortcut is only available when $g<9\cdot2^W$. For larger heights use `.paper`. The default sampler connects all positions in a group. To keep degree bounded as $g$ grows, supply sparse tables selected before processing the tags. Creating an experiment checks table dimensions and indices. Call `verifySamplers` separately when you need exhaustive certification.

The symbolic profile supports $1\le W\le123$ and a 64-bit height. Materialized counts and addresses must fit `usize`. An oversized layout returns `Overflow`. A full core survey can still be expensive on a representable layout. For fixed $W$, the proof's linear bound allows very large constants.

## Local metric tests

The [core](../src/probe_core.zig) distinguishes radial and diagonal links, tile moves, fixed cables, joins, catalyst equalities and installed probes. `Search.ball` returns a borrowed induced ball. It stays valid until the next query on that search. Hop distance uses only core links. A probe is tested precisely when both endpoints are already present. Every demand occurrence has its own index.

`Experiment.measure(a, s, x, y, initial, updated)` computes the same exact margin as `inspect` plus two floating-point discrepancy estimates. Each provider implements `table(ball) ![]const probes.core.Metric`. For example, `probes.core.Uniform{ .entries = &.{.frame} }` collapses each layer to a single point of the assumed flat. The zero metric is always included. A custom table may supply a line or a dense distance matrix in ball-local order.

A finite table gives an upper bound in exact arithmetic if its entries are admissible modular spectral metrics. Zig does not decide spectral admissibility. A large error against a finite table alone cannot establish inconsistency. The floating-point survey also incurs rounding error.

## Lean results

Import [`AtgCheck.ProbeReplay`](../verify/AtgCheck/ProbeReplay.lean). The declarations below live in `AtgCheck.Probe`.

| Declaration | Statement |
|---|---|
| [`common_coordinates`](../verify/AtgCheck/ProbeReadings.lean) | Recovers Euclidean coordinates on a path or chain from the original catalyst and link bounds, under exclusion of the next flat. |
| [`Ball.attained` and `Ball.advice`](../verify/AtgCheck/ProbeBall.lean) | Proves existence of a minimizing metric and finite advice up to any positive tolerance on a compact box. |
| [`Masks.exists_advice`](../verify/AtgCheck/ProbeStrings.lean) and [`Subdivision.work`](../verify/AtgCheck/ProbeAlgorithm.lean) | Proves the string-table bound for arbitrary dyadic radices and a linear budget for the greedy construction, including full scans. |
| [`Subdivision.Kit.changes`](../verify/AtgCheck/ProbeBuilt.lean) | Gives a uniform Lipschitz constant for the normalized discrepancy on the constructed graph. |
| [`distance_changes`](../verify/AtgCheck/ProbeTheorem.lean) and [`Subdivision.activated`](../verify/AtgCheck/ProbeAlgorithm.lean) | Proves the positive lower limit for all sufficiently large eligible scales, and the quantitative gap for the constructed layouts on arbitrary sequences of permutations. |
| [`Exact.Setup.mark_eq`](../verify/AtgCheck/ProbeOrdering.lean), [`.loss_eq`](../verify/AtgCheck/ProbeSums.lean) and [`.margin_eq`](../verify/AtgCheck/ProbeThresholds.lean) | Identifies the integer marking, divergence and margin formulas with the real-valued definitions. |
| [`Exact.Setup.verified`](../verify/AtgCheck/ProbeReplay.lean) | Deduces a strictly positive integer margin from explicit finite bounds, per-root witnesses and any valid maximal packing. |

[Generated cases](../tools/probe_cases.zig) compare stage sizes, a full tile stream, every signed mark of a small example, and exact scalar charges with Lean. [Mutation tests](../tools/probe_mutations.py) alter the results and require kernel rejection. These checks cover the mathematical specifications and the emitted finite examples. Full Zig execution semantics remain outside this proof.
