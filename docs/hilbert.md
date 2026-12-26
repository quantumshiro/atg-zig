# Isometric placements and tensor prices

Two placements agree when every pair of **labels** has the same distance. They may have repeated sites and different ambient dimensions. In the example below, three standard basis vectors in three dimensions lie in an affine plane.

## Reconstruct a placement

```zig
const std = @import("std");
const atg = @import("atg");

test "three points span a plane" {
    const a = std.testing.allocator;
    var x = try atg.Matrix(atg.Rational).identity(a, 3);
    defer x.deinit();
    var d = try atg.hilbert.distances(a, x);
    defer d.deinit();
    var frame = try atg.hilbert.realize(a, d);
    defer frame.deinit();
    try frame.verify(d);
    try std.testing.expectEqual(2, frame.dimension());
    try std.testing.expect((try frame.distanceSquared(1, 2)).eql(atg.Rational.int(2)));
}
```

[hilbert.zig](../src/hilbert.zig) uses a matrix of **squared** distances D. With an origin o, the Gram entries are

$$G_{ij} = (D_{io} + D_{jo} - D_{ij})/2.$$

The factorization stores a rational matrix L and positive rational weights w. The physical coordinate in column k is $L_{ik}\sqrt{w_k}$. A zero pivot forces the whole residual row to be zero. A negative pivot or a nonzero residual row with a zero pivot gives `error.NotEuclidean`. The number of retained columns is the affine dimension. The empty placement and a constant placement both use zero columns.

- `hilbert.congruent` compares labeled rational coordinates directly.
- `Frame.verify` checks every pair and the positivity of the weights.
- `Frame.affineSquared` accepts signed barycentric coordinates summing to one.
- `Frame.coordinates` materializes approximate coordinates in `f64`. Every other operation above uses checked rational arithmetic and can return an overflow error.

## What Lean proves

[Flats.lean](../verify/AtgCheck/Flats.lean) defines one compatible family of prices on rational tensors using OpenAI’s modular comparison. For any two real inner product spaces and any finite label type, `isometry_invariant` identifies the pullbacks of those prices whenever the two distance tables agree. The equality holds for every tensor on the labels. The result includes translations, reflections and embeddings into higher dimensions.

1. [FrameAverage](../verify/AtgCheck/FrameAverage.lean) integrates a four-point inequality over a compact group. It bounds the squared change under simultaneous commuting reflections by the sum of the individual energies.
2. [FramePrice](../verify/AtgCheck/FramePrice.lean) and [Frames](../verify/AtgCheck/Frames.lean) use transport, convexity and orthogonality to control this sum on a bundle of rotated copies. The bound is independent of the number of copies before normalization.
3. [FrameSelection](../verify/AtgCheck/FrameSelection.lean) selects one frame for a finite list of tests. Rescaling n copies by $1/\sqrt n$ makes the discrepancies tend to zero.
4. [Invariant](../verify/AtgCheck/Invariant.lean) uses compactness to satisfy all the reflection identities. Translations and successive reflections align any two congruent finite configurations. [Coherent](../verify/AtgCheck/Coherent.lean) transfers this choice through finite spans to all real inner product spaces.

[Gram.lean](../verify/AtgCheck/Gram.lean) connects the rational certificates to real Euclidean distance. The example in `zig build verify` includes a repeated label, recomputes the original and reduced squared distances in Lean and applies the general theorem. Changing a distance in `zig build verify-negative` invalidates both distance proofs.

The selected price uses classical choice. This proof of the isometry property in Corollary 5.9 uses OpenAI’s `Price ℚ`. Applying it to the paper’s exact formulation also requires the comparison in Definition 5.1 to agree with the Lean relation. The reconstruction checks a finite input and supplies no numerical oracle for the chosen price.

[Documentation](README.md) · [Proof scope](verification.md)
