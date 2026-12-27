# Theorems, definitions and lemmas

Look up a result by its printed number in *Arithmetic tensor geometry* (December 9, 2026). For parenthesized numbers such as (3.2), see the [equation guide](coverage.md).

Each row gives a starting point in Zig. The Lean column links to a related declaration in the verification project. Some declarations prove a special case, use additional hypotheses or supply one step of the argument. A row in this index does not certify a whole theorem or the Zig implementation. See [verification scope](verification.md).

```zig
const atg = @import("atg");
const std = @import("std");

test "look up two different references" {
    const info = atg.paper.result("5.9").?;
    try std.testing.expectEqualStrings("Corollary", info.kind);
    const sameDistances = atg.paper.api("5.9");
    try std.testing.expect(@TypeOf(sameDistances) == @TypeOf(atg.hilbert.congruent));
    const upper = atg.paper.equationApi("3.2");
    try std.testing.expectEqual(@as(f64, 7), try upper(2, 3, 4));
}
```

The runtime lookups `result` and `equation` return `null` for an unknown reference. The compile-time lookups `api` and `equationApi` return the referenced function or type. Section 15 has two numbered displays and no numbered theorem. See [rail recovery](../src/rails.zig), [the controller](../src/controller.zig) and [the pipeline](../src/pipeline.zig).

<!-- Generated from src/paper.zig by tools/check_coverage.py --write. -->

## Section 1

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem 1.1 p.2 | Planar prices and stability | [`bounds.Budget.traceBound`](../src/bounds.zig) | [`stability`](../verify/AtgCheck/Accuracy.lean) | Evaluates (1.1). Lean proves the two-error inequality for any shared product in positive finite dimension and supplies the spatial price systems through High.basics. |
| Corollary 1.2 p.3 | Lower bound per copy | [`bounds.PerCopy.compute`](../src/bounds.zig) | [`lower_bound`](../verify/AtgCheck/WireSums.lean) | Computes the finite losses. Lean derives both liminf bounds from the tensor decompositions, convergence and restriction hypotheses, including the maximum over a subexponential menu. |

## Section 2

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem 2.1 p.6 | Rank with two errors | [`rank_proof.inspect`](../src/rank_proof.zig) | [`robust`](../verify/AtgCheck/BundleCut.lean) | Computes an exact rational witness. Lean derives the block layout and rank product from OpenAI’s shared labels for every cut, then proves the two-error bound with a floor of one. |

## Section 3

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Proposition 3.1 p.8 | Spectral order and scalar extension | [`spectral.Profile.validate`](../src/spectral.zig) | [`spectral`](../verify/AtgCheck/Spectral.lean) | Tests finite profiles. Lean proves compactness, strict comparison with one copy bound for every power and invariance under field extensions. |
| Lemma 3.2 p.9 | Joint convexity | [`metric.checkSegment`](../src/metric.zig) | [`joint`](../verify/AtgCheck/SpatialLaws.lean) | Tests a finite segment. Lean proves joint convexity on arbitrary spectral spaces. |
| Proposition 3.3 p.9 | Spectral geometry | [`metric.quotient`](../src/metric.zig) | [`stability`](../verify/AtgCheck/SpatialLaws.lean) | Forms a metric quotient. Lean proves stability under rescaling, completion and pointed ultralimits, with a complete geodesic extension. |
| Theorem 3.4 p.9 | Squared midpoint inequality | [`metric.comparison`](../src/metric.zig) | [`cat`](../verify/AtgCheck/SpatialLaws.lean) | Checks the squared inequality on finite data. Lean proves CAT(0) comparison on geodesic spectral spaces. |

## Section 4

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Corollary 4.1 p.9 | Readable labels and blocks | [`copy.Label.extend`](../src/copy.zig) | [`copy_law`](../verify/AtgCheck/ReadableBlocks.lean) | Constructs copies and optimizes block estimates. Lean proves OpenAI’s CopyLaw for all fields and placements, including arbitrary probability vectors supported on nonzero blocks. |
| Theorem 4.2 p.10 | Flat diagonal law | [`gaussian.spatialWidth`](../src/gaussian.zig) | [`convex_diagonal_law`](../verify/AtgCheck/Width.lean) | Angular integration through dimension three. Lean covers convex Euclidean regions in every finite dimension. |
| Lemma 4.3 p.11 | Three-point upper bound | [`metric.diversity`](../src/metric.zig) | [`triangle`](../verify/AtgCheck/SpatialLaws.lean) | Computes a finite diversity. Lean proves the perimeter bound for any triple in a spectral space. |

## Section 5

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Definition 5.1 p.12 | Dyadic comparison | [`modular.Witness.checkWide`](../src/modular.zig) | [`belowMod_iff`](../verify/AtgCheck/DirectCopies.lean) | Checks one power with both errors. Lean proves equivalence to OpenAI’s comparison for dyadic supplies and rational targets. |
| Lemma 5.2 p.12 | Semiring preorder | [`restriction.Maps`](../src/restriction.zig) | [`comparison`](../verify/AtgCheck/Flatten.lean) | Composes local restrictions. Lean proves the modular semiring laws and rank monotonicity across every bipartition. |
| Lemma 5.3 p.13 | Modular spectral comparison | [`comparison.Family.check`](../src/comparison.zig) | [`paper_spectral`](../verify/AtgCheck/ModularLaws.lean) | Checks finite combinations. Lean proves equivalence with simultaneous modular spectral inequalities for a dyadic supply. |
| Lemma 5.4 p.14 | Even radices | [`restriction.EvenWitness.check`](../src/restriction.zig) | [`RadixCompare.dyadic`](../verify/AtgCheck/EvenRadix.lean) | Checks individual witnesses. Lean converts comparisons for every even radix to dyadic comparisons. |
| Lemma 5.5 p.14 | Insertion on a segment | [`metric.checkSegment`](../src/metric.zig) | [`insertion`](../verify/AtgCheck/SpatialLaws.lean) | Checks the distance conditions. Lean inserts a site at any parameter on a segment while preserving all existing tensor evaluations. |
| Lemma 5.6 p.15 | Filling a cube | [`cube.Box.distanceSquared`](../src/cube.zig) | [`cube`](../verify/AtgCheck/Solid.lean) | Checks exact squared corner distances and computes interpolants. Lean proves isometry of the entire solid cube in any CAT(0) space. |
| Proposition 5.7 p.15 | Extension of modular spaces | [`cube.Box.violation`](../src/cube.zig) | [`exclusion`](../verify/AtgCheck/CubeGap.lean) | Finds a pair violating an ordinary-distance tolerance on a finite table. Lean proves complete extension, the modular line and a uniform gap under the missing-flat hypothesis. |
| Theorem 5.8 p.16 | Euclidean modular flats | [`hilbert.realize`](../src/hilbert.zig) | [`euclidean_flat`](../verify/AtgCheck/Flats.lean) | Reconstructs finite rational squared-distance tables. General existence uses OpenAI’s comparison. |
| Corollary 5.9 p.16 | Invariant Hilbert-space functionals | [`hilbert.congruent`](../src/hilbert.zig) | [`isometry_invariant`](../verify/AtgCheck/Flats.lean) | Proves equal prices for all congruent finite placements in OpenAI’s model, across ambient dimensions. |
| Lemma 5.10 p.17 | Wire templates | [`template.search.solve`](../src/template.zig) | [`bundles`](../verify/AtgCheck/WireTemplates.lean) | Solves for dyadic coefficients on supplied signed restrictions. Lean proves existence at all large widths under the spectral condition with one constant for both precision windows. |
| Corollary 5.11 p.17 | Products of templates | [`template.batch.truncate`](../src/template.zig) | [`Batch.product`](../verify/AtgCheck/TemplateProduct.lean) | Accumulates reachable width pairs with sparse multiprecision coefficients. Lean proves both tail estimates, including the ceiling in the high exponent. |

## Section 6

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem 6.1 p.18 | High-precision lower bound | [`high.plan`](../src/high.zig) | [`bound`](../verify/AtgCheck/HighBound.lean) | Builds finite binary profiles with an exact denominator selector. Lean proves the finite threshold, both asymptotic bounds and the sublinear penalty case. |
| Lemma 6.2 p.19 | Subsequence comparison | [`lift.Schedule.budget`](../src/lift.zig) | [`lifting`](../verify/AtgCheck/Lifting.lean) | Builds integral test rows and computes precision and selector budgets. Lean proves both subsequence results and OpenAI’s non-strict Lifting interface for all normalized prices. |

## Section 7

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Lemma 7.1 p.23 | Boundary flux | [`flux.optimize`](../src/flux.zig) | [`flux`](../verify/AtgCheck/FluxBound.lean) | Finds the optimal determining sets. Lean proves the general boundary bound in both error modes, including uniform thresholds for variable walls and leg sets. |

## Section 8

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem 8.1 p.27 | Modular approximation | [`bounds.Budget.geometric`](../src/bounds.zig) | [`result`](../verify/AtgCheck/Accuracy.lean) | Evaluates the loss. Lean proves the sharp bound, geometric minimization, parity and trace consequences for both modes in all positive finite dimensions. |
| Lemma 8.2 p.27 | Tests by auxiliary wires | [`spectral.Profile.probe`](../src/spectral.zig) | [`basics`](../verify/AtgCheck/Calculus.lean) | Constructs finite probes. Lean proves that a single auxiliary wire product works for a finite list of tensors in every positive Euclidean dimension. |
| Theorem 8.3 p.31 | Correlation | [`bounds.correlationLower`](../src/bounds.zig) | [`agreement`](../verify/AtgCheck/Accuracy.lean) | Computes the correlation lower bound. Lean proves the inequality and the equality cases for every nonempty subalphabet. |
| Corollary 8.4 p.32 | One averaged functional | [`symmetry.average`](../src/symmetry.zig) | [`agreement`](../verify/AtgCheck/Accuracy.lean) | Averages supplied actions. Lean constructs one probability measure whose average passes every correlation test and is additive on nonzero products. |
| Corollary 8.5 p.33 | Opposite terminals | [`bounds.oppositeLower`](../src/bounds.zig) | [`coordinate`](../verify/AtgCheck/Coordinate.lean) | Evaluates the bound. Lean proves the logarithmic loss for arbitrary opposite unit vectors and a uniform square-root threshold when B ≤ n². |

## Section 9

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem 9.1 p.35 | Conditional acceleration | [`accelerator.conditional`](../src/accelerator.zig) | [`Certified.split`](../verify/AtgCheck/CertifiedSpeed.lean) | Finds finite replacements. Lean proves the OpenAI worker version with a common denominator, price savings and both errors at 1000E. Its scale and input interface differ from the paper’s. |
| Lemma 9.2 p.37 | Substitution at fixed precision | [`substitution.wide.evaluate`](../src/substitution.zig) | [`substitution`](../verify/AtgCheck/SubstitutionSum.lean) | Contracts signed programs with weighted template rows. Lean proves both error estimates for arbitrary finite path sums and a linear exponent bound for template expansions. |

## Section 10

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Lemma 10.1 p.39 | Precision compression | [`task_sum.verify`](../src/task_sum.zig) | [`verify`](../verify/AtgCheck/TaskContract.lean) | Checks a supplied sum of graph blocks, traffic, surviving paths and whole-entry substitutions. Lean proves signed expansion, error composition and the path bound under the local and size hypotheses. |
| Lemma 10.2 p.50 | Sparse compaction | [`compaction.Graph.solve`](../src/compaction.zig) | [`compaction`](../verify/AtgCheck/SparseMatching.lean) | Builds and certifies fixed graphs offline. Lean proves bounded degrees and simultaneous matching for all allowed active sets. The greedy scan and reserve queue have linear cost for a fixed input ratio. |
| Lemma 10.3 p.50 | Lifting a sorter | [`columnsort.Plan.run`](../src/columnsort.zig) | [`lifting`](../verify/AtgCheck/ColumnStable.lean) | Lifts any short device by four fixed passes. Lean proves stability with sentinel padding, the polynomial position bound and bounded depth for fixed powers. |

## Section 11

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Lemma 11.1 p.51 | One compression step | [`island_ram.Program.compile`](../src/island_ram.zig) | [`complete`](../verify/AtgCheck/IslandRam.lean) | Compiles graph blocks to a common tagged RAM and verifies the exact signed sum and support. Lean proves this finite identity, the stopping bounds and, with the packed word-program and traffic hypotheses, the asymptotic circuit size. |

## Section 12

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem 12.1 p.55 | Probe-induced distance changes | [`potential.probes.Experiment.measure`](../src/potential.zig) | [`distance_changes`](../verify/AtgCheck/ProbeTheorem.lean) | Proves the positive lower limit under exclusion of the next flat. ProbeAlgorithm covers the constructed layout, greedy packing and control work. ProbeReplay relates the exact grid arithmetic to the real margin. |

## Section 13

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Lemma 13.1 p.57 | Tagged routing layer | [`routing.Route.init`](../src/routing.zig) | [`Display.split`](../verify/AtgCheck/TagRouteDecompose.lean) | Under exclusion of the next flat, Lean constructs uniform permutation controllers. It proves the signed expansion and truncation bounds for locally certified cuts and constructs a Section 14 layer from the resulting integral products. |

## Section 14

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Lemma 14.1 p.65 | Descent to smaller stages | [`descent.machine.execute`](../src/descent.zig) | [`descent`](../verify/AtgCheck/StageDescentMachine.lean) | Checks stage contractions, assignments, delays and integer scale bounds on supplied transitions. Lean proves uniform precision and price saving, the common denominator and the iterated size estimate given the per-stage constructions. |

## Section 16

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Definition 16.1 p.76 | Polynomial certificate | [`polynomial.CutCertificate`](../src/polynomial.zig) | [`Certificate`](../verify/AtgCheck/S16Certificate.lean) | Lean specifies the general polynomial certificate. Zig verifies polynomial cut rank on a finite grid. S16Minors.universal proves that this suffices for all complex assignments. |
| Lemma 16.2 p.77 | Modular obstruction | [`radix.Recovery.init`](../src/radix.zig) | [`obstruction`](../verify/AtgCheck/S16Modular.lean) | Rounds whole products and recovers Gaussian Laurent coefficients with tail bounds. Lean proves the modular obstruction along unbounded parameter sequences with one threshold for all sufficiently large powers. |
| Lemma 16.3 p.78 | Covering | [`transfer.local.Problem`](../src/transfer.zig) | [`covering`](../verify/AtgCheck/S16Covering.lean) | Lean proves the exact weighted covering threshold at all places of any number field. Zig searches the trace-dual coefficient box with rational root enclosures and explicit resource limits. |
| Theorem 16.4 p.79 | Archimedean transfer | [`transfer.ArchTransfer`](../src/transfer.zig) | [`plane`](../verify/AtgCheck/S16ArchSpecialize.lean) | Encloses the selected trace and residual. Lean proves the archimedean obstruction for varying bundles, fields and selected places under the growth and certificate hypotheses. |
| Theorem 16.5 p.81 | Transfer on a flattening | [`bounds.rankLower`](../src/bounds.zig) | [`cut`](../verify/AtgCheck/S16ArchSpecialize.lean) | Computes finite rank estimates. Lean proves the archimedean transfer theorem for cuts using the flattening bound. |
| Lemma 16.6 p.82 | Positive-measure interpolation | [`transfer.samples.Grid`](../src/transfer.zig) | [`interpolation`](../verify/AtgCheck/S16Interpolation.lean) | Selects hierarchical samples from finite candidates and verifies all coefficient rows. Lean proves existence with a uniform bound on any positive-measure subset of the polydisc. |
| Theorem 16.7 p.82 | Transfer at a finite prime | [`transfer.PrimeTransfer`](../src/transfer.zig) | [`plane`](../verify/AtgCheck/S16Theorem.lean) | Computes local corrections, recovers coefficients on a monic chart and checks the resulting trace. Lean proves finite-prime transfer in the original polynomial coordinates. |
| Corollary 16.8 p.85 | Finite-place flattening | [`rank_proof.inspect`](../src/rank_proof.zig) | [`cut`](../verify/AtgCheck/S16Theorem.lean) | Checks rank and trace data. Lean proves transfer on a varying cut in the original polynomial coordinates. |
| Corollary 16.9 p.85 | Transfer on a line | [`transfer.selectedPower`](../src/transfer.zig) | [`line`](../verify/AtgCheck/S16Theorem.lean) | Evaluates selected embeddings. Lean derives the line from two sites and proves transfer at archimedean and finite places. |

## Section 17

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Lemma 17.1 p.87 | Two-phase circuit bound | [`circuit.inspectComplete`](../src/circuit.zig) | [`both`](../verify/AtgCheck/RouteComplexity.lean) | Checks finite circuits and dyadic size certificates. Lean derives the large-scale bound for both circuit families from the original matrices under the size, rank, spacing, factor, norm and scarcity hypotheses, including degree, height and inverse gap. |

## Appendix A

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem A.1 p.92 | Gaussian cut formula | [`code.Code.bounds`](../src/code.zig) | [`gaussian_cut_formula`](../verify/AtgCheck/AppAbelian.lean) | Builds the cut partition and identity minor, and encloses the integral numerically. Lean proves the exact integral for finite abelian codes and their cosets on a Euclidean flat over any field. |
| Lemma A.2 p.93 | Segment extrusion | [`code.Code.extrudedBounds`](../src/code.zig) | [`segment_extrusion`](../verify/AtgCheck/AppAbelian.lean) | Computes interval bounds for a segment. Lean proves both inequalities over any field, including positive characteristic. |
| Corollary A.3 p.94 | Zonotope extrusion | [`code.Code.extrudedBounds`](../src/code.zig) | [`zonotope_extrusion`](../verify/AtgCheck/AppAbelian.lean) | Computes a sum of segment widths. Lean proves the price formula for arbitrary repeated placements with the stated support function. |
| Lemma A.4 p.94 | Successive digits | [`code.Digits.verify`](../src/code.zig) | [`index_digits`](../verify/AtgCheck/AppOrdinal.lean) | Verifies an entire radix table. Lean proves the packed coset indexing, exact radix ratios, independence and prefix decoding in every reading order. |
| Proposition A.5 p.94 | Projection order | [`gaussian.codeBounds`](../src/gaussian.zig) | [`projection_order_formula`](../verify/AtgCheck/AppAbelian.lean) | Computes deterministic enclosures for the greedy integral. Lean proves equality with the spectral price, including projection ties. |

## Appendix B

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem B.1 p.97 | Scored exterior powers | [`exterior.finiteMaximum`](../src/exterior.zig) | [`scored_exterior`](../verify/AtgCheck/AppScoredRates.lean) | Computes finite maxima and estimates the integral. Lean proves the expectation formula and finite logarithmic gap over every field, with corollaries for minors, shears and binary scores. |
| Lemma B.2 p.98 | Finite-length error | [`exterior.finiteGap`](../src/exterior.zig) | [`finite_length`](../verify/AtgCheck/AppBlockLimit.lean) | Evaluates the finite gap. Lean proves convergence, attainment and the logarithmic finite-length error for nonzero one-color tables, including signed determinant sectors. |
| Lemma B.3 p.99 | Spans and common inputs | [`exterior.substitute`](../src/exterior.zig) | [`submodular`](../verify/AtgCheck/AppSubmodular.lean) | Computes signed minors and spanning substitutions. Lean proves invariance, the grouped coefficient, the direct sum and triangular formulas and submodularity under the spanning hypothesis. |
| Lemma B.4 p.100 | Common segments | [`exterior.support.Placement`](../src/exterior.zig) | [`compact_common`](../verify/AtgCheck/AppScoredMinkowski.lean) | Evaluates support functions and the scored line integral. Lean proves additivity for a common nonempty compact summand and identifies the compact cost with the expected optimum for spanning families. |
| Lemma B.5 p.100 | Scalar formula | [`exterior.Bases.scoredLine`](../src/exterior.zig) | [`compact_scalar`](../verify/AtgCheck/AppScoredMinkowski.lean) | Computes the rank-one formula in natural logarithms. Lean proves the compact scalar formula, finite convex-hull correspondence and one-dimensional upper-envelope algorithm. |
| Proposition B.6 p.102 | Lifting the scalar formula | [`exterior.Bases.scored`](../src/exterior.zig) | [`lift_basis`](../verify/AtgCheck/AppScoredPrice.lean) | Estimates higher-dimensional integrals. Lean lifts the scalar identity to maximizing bases, proves the greedy criterion and bounds the truncation and sampling errors for ideal independent draws. |
