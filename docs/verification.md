# Verification scope and open problems

[Run the Lean checks](../verify/README.md) · [Find an equation in the code](coverage.md)

## What the proofs establish

**Euclidean flats.** In [Flats.lean](../verify/AtgCheck/Flats.lean), `hilbert_modular` uses OpenAI’s existence theorem in every dimension to obtain a price on any real inner product space. It reproduces distances and satisfies homogeneity, convexity and the finite-subsystem modularity condition `IsModRates`. [Isometry invariance](hilbert.md) holds for a common choice across all dimensions, including different ambient spaces. The definition `selectPrice` uses classical choice and supplies no executable Zig evaluator.

**Comparison.** [Definition 5.1](comparison.md) is equivalent to OpenAI’s singleton order for a fixed dyadic supply and rational target. This includes grouping points, spectators and arbitrary subsequent rational restrictions. The proof uses both errors and a linear height bound.

**Spectral comparison.** [Spectral.lean](../verify/AtgCheck/Spectral.lean) proves Proposition 3.1 over arbitrary fields. Compactness converts strict pointwise inequalities to a gap of one bit at a common power. That bit covers the cost of descending from an extension field. A fixed diagonal factor can then be reused, giving one copy bound for every exponent. This is an existence proof. It does not compute the maximum over all spectral points.

**Modular prices.** [ModularLaws.lean](../verify/AtgCheck/ModularLaws.lean) proves the modular semiring laws, spectral separation and field extension. [SpatialLaws.lean](../verify/AtgCheck/SpatialLaws.lean) uses these results to obtain geodesic extensions that preserve every old tensor value.

**High precision.** [Theorem 6.1](high-precision.md) is proved for arbitrary finite terminal sets in Euclidean spaces. [Calculus.lean](../verify/AtgCheck/Calculus.lean) also proves OpenAI’s simultaneous probe statement in Lemma 8.2.

**Subsequence lifting.** [Lemma 6.2](lifting.md) is proved for both errors. The proof uses the denominator limsup and the ordinary spectral inequalities on an unbounded subsequence. It gives the full modular comparison.

**Movement.** [Signed interpolation](movement.md) proves OpenAI’s `Copy.Tools` for arbitrary terminal layouts and joint laws.

**Boundary flux.** [Lemma 7.1](flux.md) holds with uniform thresholds for both error modes. The Lean proof also identifies the largest attainable flux with the width of the determining-set polytope.

**Stability and correlation.** [The two-error proof](tiling.md) gives Theorem 8.1 and the trace inequality (1.1) for real and complex spectra. It discharges the premises of OpenAI’s correlation argument and proves Corollary 8.5 with a bound uniform over opposite unit vectors. The proofs of both conclusions in [Corollary 1.2](width.md) now start from the error decomposition at every power.

**Weighted substitution.** [Lemma 9.2](substitution.md) holds for real parameters, arbitrary finite blocks and signed integer path weights. The linear exponent estimate uses the template digit bounds. A Zig example checks the rounding of both rates and both corrections at a boundary of the exponent window.

**Readable blocks.** [ReadableBlocks.lean](../verify/AtgCheck/ReadableBlocks.lean) proves both assertions of Corollary 4.1 using words of fixed composition, a Kraft inequality and the resulting bound for arbitrary distributions supported on nonzero blocks.

**Rank bounds.** [BundleCut.robust](../verify/AtgCheck/BundleCut.lean) derives the identity blocks from the shared labels on each cut, including repeated ports, and proves Theorem 2.1 with the two error bounds. In Zig, `rank_proof.inspect` finds blocks and a nonzero minor in rational input. It also uses the determinant’s 2-adic valuation to compute an integer lower bound.

**Conditional acceleration.** [The OpenAI worker model](acceleration.md) now has a quantitative mesh construction and an explicit common denominator for the discarded terms across all recursion levels. Lean proves the correction price bound, both errors at 1000E and the diagonal implication under a uniform squared cube gap. [The port guide](ports.md) distinguishes the word mesh from the paper’s fixed-degree family.

**Six-point substitution.** [The grid and energy bounds](shrink.md) give a common finite supply menu at all modular prices and prove (10.2) and (10.3), including both corrections and the two balanced subdivisions.

**Sparse routing.** [Lemmas 10.2 and 10.3](sorting.md) give one bounded-degree graph for all permitted subsets, a greedy scan with reserve matching and a stable lifted sorter with explicit call and depth bounds.

**Recursive execution.** [Graph changes](chain.md) preserve the signed sum given the local certificates. The [delayed memory checks](delayed.md) account for gaps and inactive rows. The [scale descent](descent.md) uses a construction at each level. [Self-application](feedback.md) recovers the identity given a valid placement and a correct program decoder.

**Transfer and circuits.** [Section 16](transfer.md) connects local correction estimates to the number field transfer theorem. [Section 17](circuit.md) derives the cost bounds for both circuits under the hypotheses of [RouteComplexity.both](../verify/AtgCheck/RouteComplexity.lean).

**Polynomial interpolation.** [Lemma 16.6](../verify/AtgCheck/S16Interpolation.lean) yields one set of sample points for all coefficients on a measurable subset of positive measure in any polydisc. [Zig](../src/interpolation_grid.zig) selects a hierarchical grid from finite candidates and verifies the coefficient weights.

**Covering over number fields.** [Lemma 16.3](../verify/AtgCheck/S16Covering.lean) gives simultaneous approximation at every place of a number field with the stated discriminant and degree threshold. The [Zig solver](../src/local_cover.zig) searches a finite box of coefficients using the trace-dual basis.

**Rail reconstruction.** [The final estimate of Section 15](rail-replay.md) combines sums of accepted terms, a bound on discarded errors and an upper bound for the price of each correction. Lean proves a finite lower bound and a uniform asymptotic obstruction for opposite pairs. The kernel checks sparse arithmetic without constructing enormous integers.

**Finite abelian codes.** [Cut ranks](../verify/AtgCheck/AppCut.lean) hold over arbitrary fields with arbitrary affine offsets. [Digits](../verify/AtgCheck/AppDigits.lean) recover symbols from each prefix of a reading order. Lean proves the [Gaussian integral identity](../verify/AtgCheck/AppChambers.lean), including ties, and the [upper bound for segment extrusion](../verify/AtgCheck/AppFork.lean).

[Appendix A](appendix-a.md) also gives the projection-order formula and the price of zonotope extrusion. [Appendix B](results.md) includes submodularity, compact scalar prices and the lift to maximizing bases.

**Connection to Zig.** Lean checks mathematical statements, concrete certificates generated by Zig and [selected Zig functions](zig-semantics.md) in a typed source model. Finite runs alone cannot decide limits, the existence of spectral points or comparisons over arbitrarily large powers.

## Open problems

| Area | Current scope | Next objective |
|---|---|---|
| Wiring substitutions (§§10–14) | [A common policy](pipeline.md) handles every tag permutation at all sufficiently large heights. Lean sums local costs and bounds the released graph. | Construct `Platform.Supply` for the paper’s input family, including the first compression, physical connections and size bounds. |
| Self-reference (§15) | Lean compiles signed local rules, proves execution on all source words and specializes to the common program. | Construct `Platform.Install` uniformly, including the second compression, traffic estimates and locally verifiable placements. |
| Large inputs | [Multiprecision](wide.md) covers networks, signed programs, descriptor sums, compression stages and [rail replay](rail-replay.md). | Reduce the cost of enumerating outputs and verify larger controllers symbolically. |
| Zig correctness | Selected source functions have proofs over their stated domains. | Derive placement assumptions from input data and verify program semantics, including rounding and memory operations. |

## Why Theorem 9.1 gives no unconditional speedup

The paper uses Theorem 9.1 in a proof by contradiction of Theorem 5.8. A modular spectral flat reproduces Euclidean distances through tensor prices. Theorem 5.8 asserts that such flats exist in every positive integer dimension.

The acceleration argument in Sections 9–15 assumes a flat exists in one dimension k and no flat exists in dimension k+1. The resulting contradiction proves existence. The argument gives no runtime guarantee for arbitrary inputs to this library.

[Documentation](README.md) · [Project overview](../README.md)
