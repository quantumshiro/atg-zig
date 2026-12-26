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
| Theorem 1.1 p.2 | Planar prices and stability | [`bounds.Budget.traceBound`](../src/bounds.zig) | [`shared_threshold`](../verify/AtgCheck/Published.lean) | Computes (1.1). Lean fixes the price of shared targets. The general stability inequality is a hypothesis. |
| Corollary 1.2 p.3 | Lower bound per copy | [`bounds.PerCopy.compute`](../src/bounds.zig) | [`lower`](../verify/AtgCheck/PerCopy.lean) | Evaluates the losses without tensor powers. Lean derives both limit statements from the finite bounds. |

## Section 2

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem 2.1 p.6 | Rank with two errors | [`rank_proof.inspect`](../src/rank_proof.zig) | [`two_error_bound`](../verify/AtgCheck/Blocks.lean) | Checks a finite rational certificate. Lean proves the matrix inequality for general finite complex matrices. |

## Section 3

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Proposition 3.1 p.8 | Spectral order and scalar extension | [`spectral.Profile.validate`](../src/spectral.zig) | [`finite_modular`](../verify/AtgCheck/Modular.lean) | Checks necessary conditions on finite profiles. The Lean link addresses the modular normalization. |
| Lemma 3.2 p.9 | Joint convexity | [`metric.checkSegment`](../src/metric.zig) | [`convex_flat`](../verify/AtgCheck/Universal.lean) | Tests a finite segment. Lean gives joint convexity for a price realizing Euclidean distance. |
| Proposition 3.3 p.9 | Spectral geometry | [`metric.quotient`](../src/metric.zig) | [`selected_distance`](../verify/AtgCheck/Flats.lean) | Constructs a finite metric quotient. The linked theorem realizes the Euclidean metric. |
| Theorem 3.4 p.9 | Squared midpoint inequality | [`metric.comparison`](../src/metric.zig) | [`flat_laws`](../verify/AtgCheck/Published.lean) | Checks inequalities on supplied distances. The Lean link assembles upstream flat laws. |

## Section 4

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Corollary 4.1 p.9 | Readable labels and blocks | [`copy.Label.extend`](../src/copy.zig) | [`readable_bound`](../verify/AtgCheck/Published.lean) | Constructs copies and evaluates finite block estimates. Lean supplies the copying bound. |
| Theorem 4.2 p.10 | Flat diagonal law | [`gaussian.spatialWidth`](../src/gaussian.zig) | [`convex_diagonal_law`](../verify/AtgCheck/Width.lean) | Angular integration through dimension three. Lean covers convex Euclidean regions in every finite dimension. |
| Lemma 4.3 p.11 | Three-point upper bound | [`metric.diversity`](../src/metric.zig) | [`selected_width`](../verify/AtgCheck/Width.lean) | Uses the triangle bound. Lean identifies widths on Euclidean flats. |

## Section 5

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Definition 5.1 p.12 | Dyadic comparison | [`modular.Witness.checkWide`](../src/modular.zig) | [`belowMod_iff`](../verify/AtgCheck/DirectCopies.lean) | Checks one power with both errors. Lean proves equivalence to OpenAI’s comparison for dyadic supplies and rational targets. |
| Lemma 5.2 p.12 | Semiring preorder | [`restriction.Maps`](../src/restriction.zig) | [`uniform_iff`](../verify/AtgCheck/Comparison.lean) | Combines local restrictions. Lean compares controlled integral families. Full closure for arbitrary dyadic representatives remains open. |
| Lemma 5.3 p.13 | Modular spectral comparison | [`comparison.Family.check`](../src/comparison.zig) | [`price_modular`](../verify/AtgCheck/Modular.lean) | Checks finite combinations. The Lean proof uses the upstream modular order. |
| Lemma 5.4 p.14 | Even radices | [`restriction.EvenWitness.check`](../src/restriction.zig) | [`even_high`](../verify/AtgCheck/Trim.lean) | Tests denominator and congruence conditions and converts finite witnesses. |
| Lemma 5.5 p.14 | Insertion on a segment | [`metric.checkSegment`](../src/metric.zig) | [`convex_flat`](../verify/AtgCheck/Universal.lean) | Checks the distance conditions. Extension preserving arbitrary old prices is a separate question. |
| Lemma 5.6 p.15 | Filling a cube | [`metric.fillCube`](../src/metric.zig) | [`euclidean_flat`](../verify/AtgCheck/Flats.lean) | Constructs finite cube configurations and checks distances. |
| Proposition 5.7 p.15 | Extension of modular spaces | [`metric.extendPlane`](../src/metric.zig) | [`hilbert_modular`](../verify/AtgCheck/Flats.lean) | Checks finite extensions. Lean gives compatible prices on real inner product spaces. |
| Theorem 5.8 p.16 | Euclidean modular flats | [`hilbert.realize`](../src/hilbert.zig) | [`euclidean_flat`](../verify/AtgCheck/Flats.lean) | Reconstructs finite rational squared-distance tables. General existence uses OpenAI’s comparison. |
| Corollary 5.9 p.16 | Invariant Hilbert-space functionals | [`hilbert.congruent`](../src/hilbert.zig) | [`isometry_invariant`](../verify/AtgCheck/Flats.lean) | Proves equal prices for all congruent finite placements in OpenAI’s model, across ambient dimensions. |
| Lemma 5.10 p.17 | Wire templates | [`template.compile`](../src/template.zig) | [`Maps.digitize`](../verify/AtgCheck/SignedMaps.lean) | Expands dyadic maps into signed restrictions. Lean proves the digit identity and polynomial overhead. |
| Corollary 5.11 p.17 | Products of templates | [`modular.truncateProduct`](../src/modular.zig) | [`Placed.mul`](../verify/AtgCheck/Palette.lean) | Truncates finite products and composes local maps. |

## Section 6

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem 6.1 p.18 | High-precision lower bound | [`bounds.heightPenalty`](../src/bounds.zig) | [`robust_price`](../verify/AtgCheck/Published.lean) | Evaluates the denominator penalty. The upstream obstruction has additional assumptions. |
| Lemma 6.2 p.19 | Subsequence comparison | [`repetition.Block.plan`](../src/repetition.zig) | [`repeat_test`](../verify/AtgCheck/DigitLayers.lean) | Proves repetition for a supplied signed dictionary with both errors. The spectral hypothesis of the general lemma needs a separate reduction. |

## Section 7

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Lemma 7.1 p.23 | Boundary flux | [`gaussian.flux`](../src/gaussian.zig) | [`copy_iff`](../verify/AtgCheck/Copy.lean) | Integrates planar flux and verifies incoming words. Lean checks the consistency condition. |

## Section 8

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem 8.1 p.27 | Modular approximation | [`bounds.Budget.geometric`](../src/bounds.zig) | [`finite`](../verify/AtgCheck/PerCopy.lean) | Evaluates geometric and entropy losses given the theorem inputs. Lean derives a bound assuming (1.1). |
| Lemma 8.2 p.27 | Tests by auxiliary wires | [`spectral.Profile.probe`](../src/spectral.zig) | [`attained`](../verify/AtgCheck/Existence.lean) | Constructs finite probes. Lean proves attainment in the planar model. |
| Theorem 8.3 p.31 | Correlation | [`bounds.correlationLower`](../src/bounds.zig) | [`noisy_price`](../verify/AtgCheck/Published.lean) | Computes correlation bounds. The upstream noisy theorem retains its own assumptions. |
| Corollary 8.4 p.32 | One averaged functional | [`symmetry.average`](../src/symmetry.zig) | [`approximate`](../verify/AtgCheck/FrameSelection.lean) | Averages given actions. The Lean link supplies a finite frame selection argument. |
| Corollary 8.5 p.33 | Opposite terminals | [`bounds.oppositeLower`](../src/bounds.zig) | [`selected_product`](../verify/AtgCheck/Width.lean) | Computes the endpoint bound and verifies shared-product weights. |

## Section 9

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem 9.1 p.35 | Conditional acceleration | [`accelerator.conditional`](../src/accelerator.zig) | [`replicate_exact`](../verify/AtgCheck/Compression.lean) | Runs conditional finite constructions. No universal speedup or general extraction from cube exclusion. |
| Lemma 9.2 p.37 | Substitution at fixed precision | [`program.evaluateWide`](../src/program.zig) | [`split`](../verify/AtgCheck/Certified.lean) | Evaluates descriptors and verifies both tails at the chosen exponent. |

## Section 10

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Lemma 10.1 p.39 | Precision compression | [`rewire.generate`](../src/rewire.zig) | [`contraction_chain`](../verify/AtgCheck/Compression.lean) | Searches finite wiring candidates. No uniform derivation from cube exclusion. |
| Lemma 10.2 p.50 | Sparse compaction | [`routing.compact`](../src/routing.zig) | [`planner_bigO`](../verify/AtgCheck/Compression.lean) | Executes finite compaction. The Lean complexity result concerns contraction planning. |
| Lemma 10.3 p.50 | Lifting a sorter | [`routing.sort`](../src/routing.zig) | [`terminal_exact`](../verify/AtgCheck/Compression.lean) | Executes finite sorting and checks permutations. No general sorting complexity proof. |

## Section 11

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Lemma 11.1 p.51 | One compression step | [`stage.Block.compile`](../src/stage.zig) | [`stage_count`](../verify/AtgCheck/Compression.lean) | Compiles a finite stage with the supplied layout and accounting. |

## Section 12

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem 12.1 p.55 | Probe-induced distance changes | [`potential.discrepancy`](../src/potential.zig) | [`hinge_divergence`](../verify/AtgCheck/Finite.lean) | Tests the scalar potential inequalities and probe constraints on finite input. |

## Section 13

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Lemma 13.1 p.57 | Tagged routing layer | [`routing.Route.init`](../src/routing.zig) | [`terminal_count`](../verify/AtgCheck/Compression.lean) | Constructs and checks supplied finite routes. Does not establish the asymptotic capacity bound. |

## Section 14

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Lemma 14.1 p.65 | Descent to smaller stages | [`descent.distribute`](../src/descent.zig) | [`stage_sum`](../verify/AtgCheck/Replay.lean) | Allocates finite records and checks composition of errors for any number of supplied stages. |

## Section 16

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Definition 16.1 p.76 | Polynomial certificate | [`polynomial.certificateSize`](../src/polynomial.zig) | [`lift_sum`](../verify/AtgCheck/Transfer.lean) | Computes finite size data. A general polynomial certificate remains an input. |
| Lemma 16.2 p.77 | Modular obstruction | [`radix.truncate`](../src/radix.zig) | [`trace_divBy`](../verify/AtgCheck/Transfer.lean) | Checks finite Laurent truncations and rational divisibility. |
| Lemma 16.3 p.78 | Covering | [`transfer.covering`](../src/transfer.zig) | [`local_to_integral`](../verify/AtgCheck/Transfer.lean) | Evaluates the covering inequality and checks local data. General covering is an existence statement. |
| Theorem 16.4 p.79 | Archimedean transfer | [`transfer.Limits.init`](../src/transfer.zig) | [`corrected_trace`](../verify/AtgCheck/Transfer.lean) | Computes finite transfer thresholds and verifies a corrected trace. |
| Theorem 16.5 p.81 | Transfer on a flattening | [`bounds.rankLower`](../src/bounds.zig) | [`two_error_bound`](../verify/AtgCheck/Blocks.lean) | Computes the finite rank estimate. Additional arithmetic hypotheses are supplied. |
| Lemma 16.6 p.82 | Positive-measure interpolation | [`polynomial.Family`](../src/polynomial.zig) | [`lift_sum`](../verify/AtgCheck/Transfer.lean) | Interpolates given samples. Selecting points from arbitrary measurable sets remains open. |
| Theorem 16.7 p.82 | Transfer at a finite prime | [`transfer.localFieldCorrection`](../src/transfer.zig) | [`trace_multiple`](../verify/AtgCheck/Transfer.lean) | Computes corrections in a specified field and checks the integral trace condition. |
| Corollary 16.8 p.85 | Finite-place flattening | [`rank_proof.inspect`](../src/rank_proof.zig) | [`trace_multiple`](../verify/AtgCheck/Transfer.lean) | Combines finite-place and rank checks on supplied data. |
| Corollary 16.9 p.85 | Transfer on a line | [`transfer.selectedPower`](../src/transfer.zig) | [`corrected_trace`](../verify/AtgCheck/Transfer.lean) | Evaluates the selected embedding at finite powers. |

## Section 17

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Lemma 17.1 p.87 | Two-phase circuit bound | [`circuit.inspectEncoded`](../src/circuit.zig) | [`slice_paths`](../verify/AtgCheck/Replay.lean) | Checks typed stages, paths and correction budgets. The full asymptotic spectral conclusion remains open. |

## Appendix A

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem A.1 p.92 | Gaussian cut formula | [`code.Code.spatialValue`](../src/code.zig) | [`selected_width`](../verify/AtgCheck/Width.lean) | Computes cut integrals in two and three dimensions. Lean gives the shared-label special case. |
| Lemma A.2 p.93 | Segment extrusion | [`code.Code.extrudedValue`](../src/code.zig) | [`segment_sum`](../verify/AtgCheck/Width.lean) | Evaluates the segment expression. The general code limit is a separate result. |
| Corollary A.3 p.94 | Zonotope extrusion | [`code.Code.extrudedValue`](../src/code.zig) | [`segment_sum`](../verify/AtgCheck/Width.lean) | Combines segment widths. Lean proves their additive mean width. |
| Lemma A.4 p.94 | Successive digits | [`code.Code.digits`](../src/code.zig) | — | Computes and decodes coset digits for a specified coordinate order. |
| Proposition A.5 p.94 | Projection order | [`gaussian.spatial`](../src/gaussian.zig) | — | Integrates the greedy formula and compares it with cut-rank evaluation. |

## Appendix B

| Reference | Topic | Zig | Related Lean declaration | Scope |
|---|---|---|---|---|
| Theorem B.1 p.97 | Scored exterior powers | [`exterior.finiteMaximum`](../src/exterior.zig) | — | Enumerates finite maxima and estimates the integral for supplied scores. |
| Lemma B.2 p.98 | Finite-length error | [`exterior.finiteGap`](../src/exterior.zig) | — | Evaluates the finite gap and uses it to bound the limit. |
| Lemma B.3 p.99 | Spans and common inputs | [`exterior.substitute`](../src/exterior.zig) | — | Computes minors and spanning substitutions. General submodularity remains open. |
| Lemma B.4 p.100 | Common segments | [`exterior.Bases.scoredLine`](../src/exterior.zig) | — | Computes the one-dimensional integral with scores. |
| Lemma B.5 p.100 | Scalar formula | [`exterior.rankOnePair`](../src/exterior.zig) | — | Computes the rank-one pair specialization in natural logarithms. |
| Proposition B.6 p.102 | Lifting the scalar formula | [`exterior.Bases.scored`](../src/exterior.zig) | — | Estimates higher-dimensional integrals. General lifting remains open. |
