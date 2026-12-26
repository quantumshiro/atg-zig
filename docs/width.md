# From a placement to a price bound

Theorem 4.2 normalizes Gaussian mean width so that a segment contributes its length. On a Euclidean flat, a shared index of size q has weight equal to its width times $\log_2 q$. Add the weights when taking a product.

| Input | Zig | Method |
|---|---|---|
| Points on a line | `geometry.Euclidean(1).diameter` | Distance between the extreme sites |
| Planar points | `geometry.delta` | Half the convex hull perimeter |
| A planar cut or projection rule | `gaussian.planar` | Integrals of linear functions over arcs |
| Three-dimensional points | `gaussian.spatialWidth` | Jumps of normal derivatives across projection tie planes |
| A three-dimensional cut or projection rule | `gaussian.spatial`, `code.Code.spatialValue` | Integrates the same jumps for the chosen prefix weights |
| Any fixed dimension | `gaussian.grid.width` | Deterministic lower and upper estimates with an explicit tail correction |
| Any fixed dimension | `gaussian.meanWidth`, `gaussian.sample` | Reproducible sampling with an estimated standard error |

## Three dimensions

A direction orders the projections of the points. The directional cut integral is a continuous piecewise linear function F of that direction. The same holds for the greedy projection rule in Appendix A. Across a plane of ties only the normal derivative changes.

For a standard Gaussian G, homogeneity gives $F(G)=G\cdot\nabla F(G)$ almost surely. Gaussian integration by parts expresses its expectation as a sum of normal derivative jumps. The marginal density at each plane is $1/\sqrt{2\pi}$, which cancels the normalization in (4.3). Conditional on the plane, the angle is uniform. Multiplying each jump by its fraction of a full circle gives the result.

[gaussian.zig](../src/gaussian.zig) groups parallel differences so simultaneous ties contribute once. The angular tolerance controls this grouping. Almost parallel directions can be sensitive to roundoff. The tests include collinear points, a flat square, repeated labels, a cube and a regular tetrahedron.

## Arbitrary dimension

[gaussian_grid.zig](../src/gaussian_grid.zig) partitions each varying coordinate into bounded intervals and two tails. Evaluating the support function at conditional means gives a lower estimate by convexity. Linear interpolation at endpoints gives an upper estimate after clipping. The added tail correction uses the sum of coordinate ranges and the exact normal first moment above the cutoff.

The bounds hold in real arithmetic. The implementation uses `f64` and does not round outwards. Work grows exponentially in the number of active axes. Set `max_evaluations` to stop before allocating the integration grid. A constant coordinate adds no work.

## A trillion copies of a shared bit

```zig
const atg = @import("atg");
const std = @import("std");

test "lower bound per copy" {
    const target = atg.Target{
        .sites = 3,
        .labels = &.{.{ .sites = &.{ 0, 1, 2 }, .dim = 2 }},
    };
    const p = try target.prices(std.testing.allocator, &.{
        .{ 0, 0 }, .{ 1, 0 }, .{ 0.5, @sqrt(@as(f64, 3)) / 2 },
    });
    const b = try atg.bounds.PerCopy.compute(p, 1_000_000_000_000, 1e-8, 1, 100_000_000, 100_000);
    try std.testing.expect(b.largest_wire > 1.49999);
}
```

The inputs after p give the number of copies, relative norm error, denominator bits, congruence bits and the binary logarithm of the number of summands. The example assumes the hypotheses of (1.1) and a wire decomposition with at most $2^{100000}$ summands. The estimate concerns the **largest** wire product divided by the number of copies.

`PerCopy.tolerance(p, gap)` returns a sufficient common ceiling for the relative error, b/q, the selector bits per copy and the reciprocal of the number of copies. Below this ceiling the loss is at most the requested gap. The bound can be conservative.

## Lean

[Width.lean](../verify/AtgCheck/Width.lean) applies OpenAI’s flat diagonal law to the coherent price. It proves the formula for a product of any finite family of labels in every finite dimension. It also proves that the width of the Minkowski sum of segments is the sum of their lengths.

[Accuracy.lean](../verify/AtgCheck/Accuracy.lean) proves (1.1) using [the two-error construction](tiling.md). [PerCopy.lean](../verify/AtgCheck/PerCopy.lean) gives the tolerance and limit estimates. [SharedPower.lean](../verify/AtgCheck/SharedPower.lean) represents each tensor power as a bundle indexed by a copy number and a label. It checks that charge and log entry count scale by n and the Frobenius norm is raised to the power n.

[SequencePrice.lean](../verify/AtgCheck/SequencePrice.lean) proves the first assertion of Corollary 1.2. [WireSums.lean](../verify/AtgCheck/WireSums.lean) proves the second assertion from a family of restrictions summing to each approximant. The proof bounds their common output price using a maximizing spatial price and a selector costing the width times the logarithm of the number of summands. Both bounds use the extended-real lower limit, so the costs need not converge.

[Documentation](README.md) · [Verification scope](verification.md)
