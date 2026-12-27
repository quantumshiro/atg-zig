# Paper-to-code reference

Find a numbered display in *Arithmetic tensor geometry* (`paper-1.pdf`, December 9, 2026, 104 pages). Each page number marks the first PDF page where the equation label starts a line. Sections without numbered displays use theorem or lemma numbers. References to equations in other works are excluded.

See also the [index of named results](results.md). Start at [src/root.zig](../src/root.zig) for public modules. Source files include tests with concrete examples. Integers, rationals and dyadics are exact within their representation limits. Real-valued computations generally use `f64`. The tables distinguish finite computations from assumptions about limits and constants.

## Sections 1–4. Shared indices and distances

| Paper reference | Zig entry points | What the implementation checks |
|---|---|---|
| (1.1) p.3 | [shared](../src/shared.zig) `Target.prices`, [bounds](../src/bounds.zig) `audit`, `Budget.geometric` | Computes shared-index weights, diameter, width and error-based lower bounds. No search for a spectral supremum over arbitrary tensors. |
| Corollary 1.2 | [bounds](width.md) `PerCopy.compute`, `PerCopy.tolerance` | Lean proves the per-copy and maximum wire bounds from the decompositions and limits. |
| Theorem 2.1 | [rank_proof](../src/rank_proof.zig) `Blocks.init`, `inspect`, [Tensor](../src/tensor.zig) `cutRank` | Flattenings, identity blocks, errors, minors and valuations. See the [Lean proof](../verify/AtgCheck/Blocks.lean) for general complex matrices. |
| Proposition 3.1 | [restriction](../src/restriction.zig) `Maps`, [spectral](../src/spectral.zig) `Profile.validate` | Checks supplied restrictions and necessary conditions on finite price tables. The [general proof](../verify/AtgCheck/Spectral.lean) establishes strict comparison and extension of existing spectral points to larger fields. Constructing a spectral point from a partial table remains open. |
| (3.1) p.8 | [geometry](../src/geometry.zig) `Plane.transport` | Computes transport cost from distances and local dimensions. |
| (3.2) p.9 | [bounds](../src/bounds.zig) `sumUpper`, `directSum` | Distinguishes an upper bound for a sum from the price of a direct sum. |
| Lemma 3.2–Theorem 3.4 | [metric](../src/metric.zig) `comparison`, `checkSegment`, `cubeError` | Compares finite distance tables. Completion and existence of a geodesic space belong to the proof. |
| (4.1) p.9 | [copy](../src/copy.zig) `Reader`, `extend`, `bounds.copyUpper` | Checks readability and computes the copied tensor and cost. See `readable_bound` in Lean. |
| (4.2) p.9 | `bounds.blocksLower`, `entropy`, [combinatorics](../src/combinatorics.zig) `multinomial` | Takes a distribution and block estimates as input. |
| (4.3) p.10 | `geometry.delta`, [gaussian](../src/gaussian.zig) `meanWidth`, `planar` | Uses [angular integration](width.md) in two and three dimensions, with deterministic bounds or sampling in higher dimensions. Lean proves the flat diagonal law and `selected_product`. |

## Sections 5–8. Two kinds of error

| Paper reference | Zig entry points | What the implementation checks |
|---|---|---|
| Definition 5.1–Lemma 5.4 | [modular](../src/modular.zig) `Witness.check`, `Witness.checkWide`, `Planes`, `restriction.EvenWitness`, [comparison](comparison.md) `Family.check` | Checks restrictions, denominators, copy counts, divisibility and even radices at a given power. The [formal comparison](comparison.md#formal-comparison) covers all sufficiently large powers, including changes of even radix and bipartition rank bounds. |
| Lemma 5.5–Corollary 5.9 | [cube](hilbert.md#fill-a-solid-box) `Box.infer`, `fill`, `metric.fillCube`, `extendPlane`, [symmetry](../src/symmetry.zig) `average` | Extends finite configurations and averages over groups. [Flats.lean](../verify/AtgCheck/Flats.lean) proves existence in all dimensions under OpenAI’s definitions. [hilbert](hilbert.md) reconstructs weighted rational frames. Lean proves isometry invariance for all finite placements in this model. The [comparison equivalence](comparison.md) holds for dyadic tensors. Evaluating the chosen functional on arbitrary tensors remains open. |
| Lemma 5.10, Corollary 5.11 | [template](templates.md) `search.solve`, `compile`, `batch.truncate` | Constructs signed terms and combines corrections. Lean proves both general statements, including the fixed margin and separate precision bounds. |
| (6.1) p.18 | `bounds.heightPenalty`, [precision](../src/precision.zig) `RankOne`, `Expansion` | Evaluates height penalties and finite power expansions. [Integer profiles](high-precision.md) implement the subdivision in the Lean proof of both asymptotic bounds. |
| Lemma 6.2 | [Lifting](lifting.md) `lift.Schedule.budget`, `lift.bank.build` | Builds integral restrictions and both error checks. Lean proves the two limit statements and OpenAI’s non-strict version. |
| Lemma 7.1 | [Boundary flux](flux.md) `flux.optimize`, `boundary.Plan.optimal`, [movement](movement.md) `grid.Plan` | Computes all determining sets, integrates the maximum and compiles planar decoders. Lean proves the general boundary bound for variable walls and inputs. |
| (8.1) p.33 | `bounds.Budget.lower`, `geometric`, `traceBound` | The [graded expansion](tiling.md) computes the two discarded parts separately. Lean proves the sharp inequality and its trace bound. |
| Lemma 8.2–Corollary 8.5 | [tiling](tiling.md) `Plan`, `bucket.choose`, `spectral.Profile.probe`, `bounds.correlationLower`, `oppositeLower` | Signed boundaries and finite price bounds. Lean proves simultaneous probes, correlation, averaging and the opposite-terminal bound. |

## Sections 9–15. Compression and recovery

[pipeline.run](../src/pipeline.zig) takes a finite sequence of stages. It treats the exact first output as Ẑ and the final retained tensor as F. It checks recovery from supplied Z and C and requires entrywise agreement at every stage boundary.

| Paper reference | Zig entry points | What the implementation checks |
|---|---|---|
| (9.1) p.36 | [program](../src/program.zig) `evaluate`, [rails](../src/rails.zig) `recover` | Splits differences and verifies finite corrections. The [conditional proof](acceleration.md) obtains a common denominator, price bound and both errors for OpenAI’s workers. |
| Lemma 9.2 | [substitution](substitution.md) `wide.evaluate` | Checks signed contractions separately from unsigned paths. Lean proves the two error bounds and linear exponent bound. |
| Lemma 10.1 | [Finite composition](chain.md) `factors.chain.compile`, [bounded search](chain.md#search-for-a-shorter-execution) `factors.search.find`, [exterior sum](task-sum.md) `task_sum.verify` | Carries signed values through multiple layout and substitution steps. The retained and discarded RAM images can both be evaluated. The general proof uses local certificates. |
| (10.1) p.40 | [energy](../src/energy.zig) `six.evaluate` | Checks squared distances exactly. [Lean](../verify/AtgCheck/SixPoint.lean) proves the six-point inequality for every CAT(0) space. |
| (10.2) p.41 | [histogram](../src/histogram.zig) `Histogram.energyBound`, [grid](../src/grid.zig) `Demand` | [One common grid](shrink.md) gives the width bound. [Six-point values](motif.md) checks the maps, selectors, pins and both corrections. |
| (10.3) p.42 | [Six-point reports](shrink-reports.md) `shrink_reports.Step.compile`, [ports](ports.md) `restore.compile` | Compares both placements across the graph blocks and checks the scaled energy bound. [Graph substitution](factors.md) also assembles the values. Lean proves the energy estimate and signed recovery with wiring certificates. |
| (10.4) p.43 | [Load tracing](dose.md) `dose.inspect` | Tracks actual contributors. Lean bounds the peak, mean, root mean square and excess loads using the arity and reuse count. |
| (10.5) p.44 | [Round checks](halving.md) `halving.Moments.check`, `halving.Search.find` | Checks the total and both moments exactly. Lean proves the one-round induction step, including the budgets for both classes of corrections. |
| (10.6) p.44 | [Small-bias lists](lanes.md) `lanes.bias.Advice.init` | Constructs a shared list. Lean proves the length, integer bias test, field projection and two-row correlation bound. |
| (10.7) p.46 | [Repacking](repack.md) `repack.compile`, `repack.verify` | Builds trees and shared cut arguments, checks each path and replays load estimates. Lean proves the common constant under the incidence bounds. |
| (10.8) p.47 | [Communication over several rounds](rounds.md) `rounds.communication`, `rounds.Assumptions.calibrate` | Checks cut widths and messages with integer powers. Lean proves the asymptotic estimate under the round, growth and incidence bounds. |
| (11.1) p.51 | [Tagged RAM](tag-ram.md) `tag_cpu.Shape.hardware`, `tag_cpu.Size.count` | Builds a uniform circuit and checks actual gates, pins and tag incidences. Lean bounds the count by a constant times $(L+2^g)w(1+\lceil\log_2 b\rceil)$ for bounded width and height ratios. |
| (11.2) p.51 | [Packed tasks](task-packets.md) `task_packets.Program.compile` | Compiles a task plan to short records. Lean proves the two-packet lookup, tiled memory consistency, uniqueness, sign and path preservation, and the visit and advice bounds. |
| (11.3) p.53 | [Graph block costs](islands.md) `islands.accounting.measure` and `islands.family.Family.prepare` | Checks transfer, advice, startup and visit costs. Stable cyclic placement bounds every physical group by twice the aggregate budget divided by the number of groups. |
| (12.1) p.55 | [Local probes](probes.md) `potential.probes.Experiment.measure` | Builds the layout and checks the exact grid margin, signed marks and disjoint chains. Lean proves the positive lower limit for the constructed family under the flat and distance hypotheses. |
| (13.1) p.57 | `stage.Stage.evaluate`, `pipeline.run`, [delayed calls](delayed.md) `tag_cpu.compileDelayed`, [switch settings](pipeline.md) `potential.probes.switches.Network.compile` | Compiles a packed RAM verifier with explicit tagged permutations. Stage evaluation sums weighted terms and applies two corrections after cutting. |
| (13.2) p.61 | `potential.chains`, `descent.Record.classify` | Totals and classifies supplied paths. Does not decide the existence of an optimal path. |
| Lemma 14.1 | [Stage execution](descent.md) `descent.machine.execute`, [rates](../src/stage_descent_rate.zig) `descent.rates.Rates.plan` | Recomputes the signed contractions, catalyst allocation, delayed volume and selector cost. The optional `dynamics` checks rounded size caps at every stage. [Factory](pipeline.md#accounting-across-heights) sums local charges across heights. [Lean](../verify/AtgCheck/StageDescentMachine.lean) proves the descent step under its layer hypotheses. |
| Self-application | [controller](../src/controller.zig) `run`, [shared program](pipeline.md#a-common-program-for-signed-gates) `controller.dictionary.Image.self` | Lean proves the controller identity for routed local tests by substituting its program into the universal execution theorem. |
| (15.1) p.70 | [Observed traces](feedback.md) `controller.capture.observe`, [rail recovery](rail-replay.md) `rails.recoverWide` | Replays controller outputs on fixed rail assignments. [Lean](../verify/AtgCheck/FeedbackCheap.lean) combines the controller price bound across those assignments. |
| (15.2) p.72 | [Self execution](feedback.md) `controller.execution.self` and `controller.capture.Observation.compare` | Checks the projected path sum, compares it with the trimmed family and recovers the identity. [Budget.next](../verify/AtgCheck/Feedback.lean) derives the next flat given an existing flat and a cofinal family of local controller, comparison and path certificates. |

`Schedule.replay` and `Schedule.replayWide` check height and call-volume limits and execute the final stage without truncation. They do not check the origin of delayed calls. `Control.descriptor` checks a shared selector and both message endpoints. It uses the sign and local settings accepted by the random-access machine (RAM).

`Advice.order` chooses physical execution order from the supplied distances, connections and lane loads while preserving logical output order. The caller supplies cuts, corrections, distance tables and accelerator outputs for this path.

### Planning guarantees

Theorem 9.1 assumes a modular k-flat exists and a modular (k+1)-flat does not. Sections 9–15 derive a contradiction to prove Theorem 5.8. The following planners make no such assumption. They cannot guarantee the shrinkage rate of Lemma 14.1 or a speedup on every input.

**General networks.** [Network.plan](../src/network.zig) eliminates one internal index per stage. It prefers smaller estimated output tables using logarithmic sizes. The order need not be optimal.

For stage i, let eᵢ be the number of output entries, dᵢ the eliminated dimension and fᵢ the number of participating factors. The stage uses eᵢdᵢ additions and at most eᵢdᵢfᵢ multiplications. Let V bound eᵢdᵢ, F bound fᵢ and L be the number of remaining factors times the output size. The total for m stages is at most mV(F+1)+L. Both V and L can grow exponentially. This count excludes planning, indexing, storage and the bit cost of scalar operations.

**Trivalent programs.** [compress](../src/compress.zig) accepts `Program.validate` inputs with entries in {0, ±1} and at most two occurrences per bit, counting output pins. A local replacement must fit a table with at most three boundary bits after extracting a common power of two. Scaling each stage by its accumulated power recovers the original value. For nonempty outputs, `plan.layers(a)` and `plan.layersWide(a)` provide stages for `pipeline.run` and `pipeline.runWide`. The stages borrow the plan.

- For b bits and g gates, set n = b+g+1. Each candidate has at most eight rows of two terms. At most b+1 passes include the final scan. Each scan and copy costs O(n). Planning takes O(n²) time with fixed-width integers. Keeping all snapshots takes O(n²) space. `Work.upper` bounds local summands by 16n².
- For r residual bits, `Terminal.next` visits each assignment once. Generating stages costs O(n·2^r) time and O(n) space beyond the plan. Consume each borrowed term before the next call. `finish` returns `TermBudgetExceeded` before enumeration if the budget is too small. Tensor evaluation and full comparison by `plan.verify` cost extra.
- [Compression.lean](../verify/AtgCheck/Compression.lean) proves elimination, stage counts, term counts and asymptotic bounds given bijective reindexing, stage equalities and per-stage work bounds. It does not prove that every Zig execution satisfies these premises.

### Conditional replication

[accelerator.zig](../src/accelerator.zig) provides two entry points for binary trivalent programs.

#### Finite search

`search` tries cyclic orders starting at different internal bits and considers intermediate stages. It also finds which pins affect the full output table. If at most three matter and a common power of two can be factored out, it attempts to synthesize one gate. It handles constants too.

A candidate must preserve every entry in pin order and lower the arithmetic bound from `Network.plan`. The comparison excludes search, verification, dyadic conversion and allocation. Default limits are 12 output bits, one million original contraction operations and eight cyclic orders. Exceeding a budget returns an error. Search offers no optimality guarantee. `Result` owns its circuit. Use `verify`, `evaluate` and `deinit` to check, execute and release it.

#### Construct a replicated circuit

```zig
// factor is a Program with 256 output pins. See the tests for wiring examples.
var family = try atg.accelerator.conditional(a, factor,
    .{ .assume_modular_k_flat_and_no_next_flat = 1 },
    .{ .h = 16, .K = 4, .A_power = 2, .q = 4, .p = 2 });
defer family.deinit();
var two = try family.batch(a, 2);
defer two.deinit();
```

1. **Choose the premise.** `assume_modular_k_flat_and_no_next_flat` records a counterfactual assumption and uses k to count rails. Zig does not decide existence. The `samples` branch checks k-cube corners and the maximum entrywise deviation of each supplied distance table from the unit (k+1)-cube in fixed point order using `f64`. This establishes neither uniform exclusion nor modular realizability. `Family.premise` records the branch.
2. **Check dimensions.** Set ε=1/q, V=2^h, P=V/h^A, log₂T=(log₂h)^4 and log₂H=K log₂h. The code checks that H divides T and verifies the pin count P and rail ratio. It uses the first 2kp pins in order, p pairs per direction.
3. **Bound size.** Size counts bits, gates and incidences. The original must fit V. Each shortened copy must fit P·2^⌊(log₂h)/q⌋, sufficient for T copies to fit e·h^ε with e=TP. The accumulated exponent j₀ must satisfy T·j₀ ≤ V³. Some factors of two may remain in hardware.
4. **Replicate.** Bundle H identical circuits with zero displacement. One term with exponent T·j₀ represents the family without extra settings. T and H stay logarithmic. `batch` materializes a power-of-two number of copies in pin-major order. Exact agreement allows C=G=L=0.
5. **Interpret failure.** Both branches use local elimination. The general derivation of wiring substitutions in Sections 10–14 and asymptotic description bounds remain open. `NoSizeWitness` means this construction missed the size limit. Other constructions may succeed.

### Nonzero errors and recursive routing

The [finite compression](finite-acceleration.md) path uses [certified](../src/certified.zig) and [wide](../src/wide.zig) for C, G and L in (9.1). [rewire](../src/rewire.zig) exchanges wires on sampled metrics and recursively splits addresses. [controller](../src/controller.zig) copies its instructions, selects branches and checks (15.1) and (15.2) for a proposed Ẑ.

## Sections 16–17. Number fields and matrix multiplication circuits

| Paper reference | Zig entry points | What the implementation checks |
|---|---|---|
| (16.1) p.75 | `shared.Target.prices` | Weights of shared-index products. |
| (16.2) p.76 | `bounds.directSum`, `sumUpper` | Upper bound on a sum given the term prices. |
| (16.3) p.77 | [radix](../src/radix.zig) `Products(n).shorten`, `Recovery` | Rounds products before taking the real part. Recovers Gaussian Laurent coefficients with explicit tail bounds. |
| (16.4) p.78 | [number_field](../src/number_field.zig) `Order.size`, [ideal](../src/ideal.zig) `Place` | Computes common denominator ideals, valuations and embeddings. Assumes irreducibility and a supplied integral basis. |
| (16.5) p.79 | `transfer.Limits.init` | Computes finite error budgets under an external polynomial growth assumption. |
| (16.6) p.80 | `transfer.correctedPower` | Sums coefficients through a given degree. |
| (16.7) p.80 | `transfer.ArchTransfer`, `Limits.selected_error_log` | Encloses the selected sum and residual by rational disks and computes the log error bound. |
| (16.8) p.82 | `transfer.Chart` | Reduces polynomials on a supplied monic chart, checks the denominator and recovers coefficients from all sheets. |
| (16.9) p.82 | `transfer.samples.Grid` | Selects samples from finite candidates. [Lean](../verify/AtgCheck/S16Interpolation.lean) proves existence and uniform multiplier bounds over sets of positive measure. |
| (16.10) p.83 | `transfer.PrimeTransfer`, `transfer.Multiplier` | Forms the corrected trace, checks divisibility and computes the rational residual. |
| (16.11) p.83 | `transfer.Chart`, `transfer.PrimeTransfer` | Clears powers of the denominator, reduces powers along the defining equation and lifts local coefficients. |
| (16.12) p.83 | `number_field.NumberField` with `Order.size` | Computes the joint size of supplied coefficients. [Lean](../verify/AtgCheck/S16Theorem.lean) bounds the coefficient growth along the family. |
| (17.1) p.86 | [circuit](../src/circuit.zig) `target`, `Presentation.evaluate`, `paths`, `audit` | Compares matrix products and independent path sums entrywise. Checks the target separately. |
| (17.2) p.86 | [routes](../src/routes.zig) `Plan.evaluate` | Evaluates specified output positions, spacing, two clusters and η². |
| (17.3) p.87 | `circuit.scale.inspect`, `circuit.inspectComplete` | Checks memory, read and factor bounds. [Lean](../verify/AtgCheck/RouteComplexity.lean) also handles asymptotic growth. |
| (17.4) p.87 | `circuit.scale.inspect`, `circuit.inspectComplete` | Checks the output conditions and gain at the supplied scale. See [circuit checks](circuit.md). |
| (17.5) p.88 | `routes.Result.target_excess` | Separates target weight from excess over chord length. |
| (17.6) p.89 | `routes.Result.gap`, `gap_after_corrections` from `circuit.inspect` | Numerically evaluates supplied routes and UV corrections. Exceptional columns incur a separate cost. |
| (17.7) p.90 | [degeneration](../src/degeneration.zig) `Split.choose`, `detourBits` | Splits digits with a supplied factor sequence. |
| (17.8) p.90 | `Split.encode`, `decode`, `reset` | Translations, carries and ambiguous columns. |
| (17.9) p.90 | `Split.read`, `specialization`, `repair`, `circuit.checkFollower` | Checks weights, exponents, surviving transitions and columns requiring repair for each scalar. |

`circuit.inspectEncoded` uses actual masks and step counts for each digit and computes detour bits for E and F. Exceptions are counted per mask and scalar. Multiple exceptions can involve the same column, so the count need not equal the correction matrix rank.

For memory dimension D and r steps, `audit` enumerates D^(r+1) paths. It returns `error.PathBudgetExceeded` if the limit is too low. Agreement with the path sum, agreement with the target and the hypotheses of Lemma 17.1 are separate checks. Use exact types for entrywise comparisons because floating-point addition depends on order.

## Appendices

| Paper reference | Zig entry points | What the implementation checks |
|---|---|---|
| (A.1) p.92 | [code](../src/code.zig) `Code.value(.cut)`, `spatialValue`, `gaussian.sample` | Angular cut integration in two and three dimensions and sampling in higher dimensions. |
| (A.2) p.93 | `Code.value`, `extrudedValue` | Evaluates finite placements. [Lean](appendix-a.md) proves the segment bound with bounded overhead. |
| (A.3) p.93 | `bounds.copyUpper`, `Code.extrudedValue` | Copy cost and extrusion along a segment. |
| (A.4) p.94 | `Code.digits`, `Code.value(.greedy)` | Digit decomposition in projection order. |
| (A.5) p.95 | `gaussian.projectionChambers`, `geometry.Plane.support` | Computes angular chambers and support. [Lean](appendix-a.md) proves the projection formula by matching both limiting bounds. |
| (A.6) p.96 | `Code.projectionSize`, `gaussian.planar` | Integrates using both projections. |
| (A.7) p.96 | `Code.cutRank` | Computes cut rank from projection cardinalities. |
| (B.1) p.97 | [exterior](../src/exterior.zig) `finiteMaximum`, `Bases.scoredLine`, `Bases.scored` | Finite-length maxima, line integration and higher-dimensional estimates. Multipoint finite evaluations require a scoring function. |
| (B.2) p.97 | `finiteGap`, `Maximum.limitInterval` | Bounds the limit using a finite-length maximum. |
| (B.3) p.99 | `minors`, `substitute`, `Bases.rankOn` | Computes shear minors and adds spanning columns. [Lean](../verify/AtgCheck/AppSubmodular.lean) proves submodularity under the spanning hypothesis. |
| (B.4) p.100 | `rankOnePair` | Logistic formula for a rank-one pair and optimal finite-length degree. Appendix B uses natural logarithms. |

## Recheck coverage

Run `zig build verify --summary all` for Zig tests and Lean checks. See the [verification guide](../verify/README.md) and [case generator](../tools/lean_cases.zig). Only some rows have Lean proofs.

With Poppler’s `pdftotext` installed, run `python3 tools/check_coverage.py` from the project root to check equation numbers, PDF pages and local links. This checks references only, without establishing mathematical or implementation correctness.

[Documentation](README.md) · [Project overview](../README.md)
