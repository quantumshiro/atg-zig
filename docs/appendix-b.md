# Appendix B · Scored exterior powers

[atg.exterior](../src/exterior.zig) takes a matrix of labelled columns, their spatial positions and their scores. For $n$ colors choose a column basis in every color. Input $i$ has degree $k_i$ if it appears $k_i$ times. The signed determinant tensor groups the choices by degree.

All scores here use natural logarithms. The limit is

$$
F = \lim_{n\to\infty}\frac{M_n}{n}
  = \mathbb E\max_{B\text{ basis}} \sum_{i\in B}(t_i+x_i\cdot Z),
\qquad
M_n = \max_{T_n(k)\ne 0}\left(P_x(T_n(k)) + \sum_i t_i k_i\right).
$$

Every column sees the **same** random vector $Z$. Its projection in every unit direction is standard logistic. In dimension zero the scores alone determine the answer. Use `blocks.nats` on scores in bits and `blocks.bitsFromNats` on the answer.

## Two examples

The first test reconstructs a three-color sector from two smaller blocks and compares it entry by entry. For two identical nonzero columns at unit distance, the finite optimum in three colors is $\ln 3$, while the limiting value per color is $\ln 2$.

For the four columns on a line, the upper envelope of the four basis scores is $\max(-2z,2,2z)$. The discarded line $z$ lies below this envelope. The remaining lines change slope at $-1$ and $1$. Their exact expectation is $2 + 4\ln(1+e^{-1})$.

The second test uses the shear from the paper. The two largest weights, 10 and 8, belong to parallel columns. A maximum basis must take a negative weight. Its total is $10-1=9$.

```zig
const atg = @import("atg");
const std = @import("std");
const ex = atg.exterior;

test "a signed block and a logistic envelope" {
    const a = std.testing.allocator;
    var pair = try atg.Matrix(i64).fromSlice(a, 1, 2, &.{ 1, 1 });
    defer pair.deinit();
    var block = try ex.blocks.reassemble(i64, a, pair, 1, 2, &.{ 2, 1 });
    defer block.deinit();
    var direct = try ex.sector(i64, a, pair, 3, &.{ 2, 1 });
    defer direct.deinit();
    try std.testing.expect(block.eql(direct));
    try std.testing.expectEqual(3, try block.cutRank(a, &.{0}));

    var degrees: [2]usize = undefined;
    const price = ex.CutPrice{ .left = &.{0}, .distance = 1 };
    const m = try ex.finiteMaximum(i64, a, pair, 3, &.{ 0, 0 }, price, &degrees);
    const interval = try m.limitInterval(1);
    try std.testing.expect(interval.lower <= std.math.ln2 and
        std.math.ln2 <= interval.upper);

    var v = try atg.Matrix(i64).fromSlice(a, 1, 4, &.{ 1, 1, 1, 1 });
    defer v.deinit();
    var b = try ex.Bases.init(i64, a, v);
    defer b.deinit();
    const x = [_]f64{ -2, 0, 1, 2 };
    const t = [_]f64{ 0, 2, 0, 0 };
    var hull = try ex.line.Envelope.init(a, b, &x, &t);
    defer hull.deinit();
    try hull.verify(b, &x, &t);
    try std.testing.expectEqual(3, hull.lines.len);
    const exact = 2 + 4 * std.math.log1p(@exp(@as(f64, -1)));
    try std.testing.expectApproxEqAbs(exact, try hull.integral(), 1e-14);
}

test "a high-weight dependent pair" {
    const a = std.testing.allocator;
    var shear = try atg.Matrix(i64).fromSlice(a, 2, 4, &.{
        1, 0, 1, 1,
        0, 1, 0, 1,
    });
    defer shear.deinit();
    const w = [_]f64{ 8, -1, 10, -3 };
    var proof = try ex.greedy.Certificate.build(i64, a, shear, &w);
    defer proof.deinit();
    try proof.verify(i64, a, shear, &w);
    try std.testing.expectEqualSlices(usize, &.{ 2, 1 }, proof.selected);
    try std.testing.expectEqual(9, try ex.switching.byLevels(proof));
}
```

## Choose an operation

All names are relative to `atg.exterior`. Zig indices start at zero. Each `init`, `build` or `certify` result with a `deinit` method owns its allocations. Matrix arguments and placement slices are borrowed.

| Task | Zig API | What it computes |
|---|---|---|
| Read a coefficient | `coefficient`, `sector` | Product of per-color determinants with the regrouping sign. The ordered target basis is color first, vector second. |
| Split and rejoin colors | `splitSign`, [blocks.spliceIndex and reassemble](../src/exterior_blocks.zig) | The sign $(-1)^{\sum_{i>j}k_i l_j}$ and a full sector reconstructed from smaller ones |
| Enumerate degrees | `Bases.init`, `DegreeTable.init` | Distinct sums of basis-incidence vectors. Zero gives the one empty sum. |
| Evaluate a finite maximum | `finiteMaximum`, `CutPrice`, `rankOnePair` | An attaining degree vector and a value for a supplied spectral system, or the binomial formula for a pair |
| Bound the limit or a multiple | `Maximum.limitInterval`, `blocks.multiples`, `blocks.transportBound` | The finite error, repeated-block interval and linear estimate from transport |
| Take minors and change columns | `minors`, `blocks.minorBound`, `substitute` | Minors of $A\otimes I_n$ grouped by block, their score-adjusted upper bound, and signed substitution for $VC$ |
| Optimize at one direction | `maxBasis`, `Bases.maximum`, [greedy.Certificate](../src/exterior_greedy.zig) | A greedy basis, exhaustive maximum or a certificate of independence and ranks at every distinct weight |
| Compare labelled sublists | `greedy.inSpan`, `greedy.maximumOn`, `greedy.submodular` | Span membership, a restricted maximum or all four terms of the submodularity inequality |
| Inspect the lift in B.6 | [switching.Cap](../src/exterior_switching.zig), `switching.stage`, `switching.byLevels` | Pair endpoint witnesses, an individual rank increment or the sum over the distinct levels |
| Integrate in one dimension | `Bases.scoredLine`, [line.Envelope](../src/exterior_line.zig), `support.line` | The exact formula in real arithmetic for a finite list or a polygon at every column |
| Integrate with zero scores in the plane | `Bases.unscoredPlane` | The planar rank integral scaled by $\ln 2$ |
| Use compact bodies | [support.Body](../src/exterior_support.zig), `support.maximum`, `support.addCommon`, `support.zonotope` | Supports of hulls plus segments and balls, and the scalar formula for translated zonotopes |
| Draw and estimate | [logistic.Noise](../src/exterior_logistic.zig), `Bases.scored`, `support.scored`, `LogisticEstimate.confidence` | Shared Gaussian mixtures, antithetic sample means and a finite-sample interval |

## What the bounds assume

The matrix must have full row rank for basis optimization. Zero rank is allowed. `maxBasis` avoids enumerating all bases. `Bases.init` inspects all $\binom{s}{r}$ column subsets, then stores every basis for reuse. `DegreeTable` removes repeats at each color. `sector` is dense and needs $\prod_i\binom{n}{k_i}$ entries. `reassemble` also visits all feasible splits of a degree vector between its two blocks. Use these routines on small matrices and short lengths.

`finiteMaximum` calls a supplied `price(K, allocator, tensor, degrees)` on each nonzero sector. The tensor and degrees are borrowed. For two distinct locations at distance $a$, `CutPrice` returns $a\ln\operatorname{rank}$ for the specified cut. A general callback must give the spectral price for the same system throughout. The interval requires the width $\Delta_x$ of those locations. Under these hypotheses the paper gives

$$
0\le nF-M_n\le s\Delta_x\ln(n+1).
$$

For a minor tensor the bound subtracts the score of the identity-complement degrees and the selected column degrees. The price of a zero minor tensor in the extended logarithmic convention is $-\infty$. The span rule also needs every mixed input to carry the same point **and** score. `greedy.inSpan` checks only the linear condition.

### Sampling

Each sample pair uses one standard Gaussian vector $G$, independent unit exponentials $\xi_j$, and the two opposite draws $\pm\sqrt{2S_m}G$, with

$$
S_m=\sum_{j=1}^m \frac{\xi_j}{j^2}
    + \frac{\pi^2}{6} - \sum_{j=1}^m\frac1{j^2}.
$$

The second and third terms replace the omitted tail by its mean. For rank $r$, spatial dimension $d$ and radius $\rho$, the bias bound is $r\rho\sqrt{\pi d/(6m^3)}$. For $p$ independent pairs, `confidence(alpha)` adds $r\rho\pi\sqrt{d/(3p\alpha)}$ to the bias bound. The resulting interval misses the ideal expectation with probability at most $\alpha$. The observed standard error is reported separately. `Bases.scored` measures radius from the first point. `support.scored` uses a bound about the origin for the spatial parts of all the bodies.

The analytic estimates assume independent ideal draws and exact real arithmetic. Zig uses a seeded pseudorandom generator, `f64` approximations and wider intermediates for the tail mean and line intersections. Floating-point roundoff has no certified allowance. Numerical rank decisions inherit the matrix implementation's arithmetic. Use an exact field when dependence is critical. Integer calculations may report overflow.

## Lean coverage

The declarations in `AtgCheck.Scored` use OpenAI's tensor, restriction, price and ordinary rate definitions. The proofs below extend them to the full scored column list. The general theorems quantify over arbitrary fields. They assume an ordinary spectral system on the whole Euclidean flat with the stated distances.

| Paper | Lean declaration | Scope |
|---|---|---|
| B.1 | [coefficient](../verify/AtgCheck/AppCoefficient.lean), [scored_exterior](../verify/AtgCheck/AppScoredRates.lean), [binary_exterior](../verify/AtgCheck/AppScoredBits.lean) | Ordered determinant, shared logistic expectation, convergence, finite error and change of logarithm base |
| B.1 examples | [pair_gap](../verify/AtgCheck/AppScoredExamples.lean), [shear_optimum](../verify/AtgCheck/AppScoredShear.lean), [minor_bound](../verify/AtgCheck/AppScoredMinorBound.lean) | Strict finite gap at length one, shear bases and square matrix minors with the [Laplace sign](../verify/AtgCheck/AppScoredLaplaceSign.lean). Zig also computes rectangular minors. |
| B.2 | [split_splice](../verify/AtgCheck/AppColorSplit.lean), [block_window and transport_bound](../verify/AtgCheck/AppScoredBlocks.lean), [finite_length](../verify/AtgCheck/AppBlockLimit.lean) | Signed products, the linear bound, superadditivity and the supremum of the normalized sequence |
| B.3 | [add_spanned](../verify/AtgCheck/AppSpan.lean), [submodular](../verify/AtgCheck/AppSubmodular.lean), [bracket](../verify/AtgCheck/AppCone.lean) | Redundant columns, overlapping spanning sublists and homogeneous lower and upper systems |
| B.4 | [common_segment](../verify/AtgCheck/AppScoredSegment.lean), [compact_common](../verify/AtgCheck/AppScoredMinkowski.lean) | Every common nonempty compact summand adds rank times its scalar value |
| B.5 | [pair_formula](../verify/AtgCheck/AppSoftplus.lean), [scalar_formula and unique_law](../verify/AtgCheck/AppLogistic.lean), [compact_scalar](../verify/AtgCheck/AppScoredMinkowski.lean) | Two inputs, a supporting measure, uniqueness and rotation invariance, and compact support functions |
| B.6 | [cap_support](../verify/AtgCheck/AppCaps.lean), [greedy_iff](../verify/AtgCheck/AppScoredGreedy.lean), [lift_basis](../verify/AtgCheck/AppScoredPrice.lean) | Simultaneous threshold witnesses, optimal basis characterization and the lift to arbitrary rank |

The [explicit mixture](../verify/AtgCheck/AppScoredMixture.lean) proves the law of the infinite series. [Tail bias](../verify/AtgCheck/AppScoredSampler.lean), [confidence](../verify/AtgCheck/AppScoredConfidence.lean) and [body confidence](../verify/AtgCheck/AppScoredBodyConfidence.lean) concern the finite iid model. [Envelope.scored_line](../verify/AtgCheck/AppScoredLineBasis.lean) proves the real integral formula for a certified upper envelope. Each retained line must come from a basis, and a retained point or chord must dominate each omitted line.

[Generated checks](../tools/appendix_cases.zig) take signs, a sector, its cut rank, a greedy witness and the retained lines from Zig. Lean checks the resulting integer data and exact real formulas. [Negative checks](../tools/appendix_mutations.py) require the kernel or proof elaborator to reject changes to the individual answers. These examples cover particular program runs.

[Appendix A](appendix-a.md) · [All results](results.md) · [Verification](verification.md)
