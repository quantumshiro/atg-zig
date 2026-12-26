# Appendix A · Gaussian cuts for abelian codes

[code.zig](../src/code.zig) computes the spectral value in bits of a subgroup code or an affine translate. The inputs are a finite list of abelian alphabets, codewords and positions in a Euclidean space. Distinct coordinates may occupy the same point.

## Four codewords, two digits

The parity code contains $(0,0),(1,1),(0,2),(1,3)$. Reading parity first gives two binary digits. Reversing the order gives radices $(4,1)$. Across the cut between the coordinates the rank is two, so placing them five units apart gives value five. Copying all symbols along a segment of length three adds $3\log_2 4 = 6$.

```zig
const atg = @import("atg");
const std = @import("std");

test "read parity first, then the original symbol" {
    const a = std.testing.allocator;
    var c = try atg.code.Code.generate(
        a, &.{ .cyclic(2), .cyclic(4) }, &.{ 1, 1 }, &.{ 0, 0 }, 4,
    );
    defer c.deinit();

    const order = [_]usize{ 0, 1 };
    var d = try c.digits(a, &order);
    defer d.deinit();
    try d.verify(a, c, &order);
    try std.testing.expectEqualSlices(usize, &.{ 2, 2 }, d.radices);
    try std.testing.expectEqual(3, try d.prefixSymbol(c, &order, &.{ 1, 1 }));

    var b = try c.cutBlocks(a, &.{0});
    defer b.deinit();
    try b.verify(a, c, &.{0});
    try std.testing.expectEqual(2, b.rank());

    const points = [_][2]f64{ .{ 0, 0 }, .{ 3, 4 } };
    try std.testing.expectApproxEqAbs(5, try c.value(a, &points, .cut), 1e-12);
    try std.testing.expectApproxEqAbs(5, try c.value(a, &points, .greedy), 1e-12);
    const estimate = try c.extrudedBounds(1, a, &.{.{0}, .{5}}, &.{.{3}}, .{});
    try std.testing.expectApproxEqAbs(11, estimate.lower, 1e-10);
    try std.testing.expectApproxEqAbs(11, estimate.upper, 1e-10);
}
```

## Choose an operation

| Question | Zig API | Result |
|---|---|---|
| Which words form the code? | `Code.generate`, `Code.init` | Enumerate generators from an offset, or validate a complete table |
| What is the tensor? | `Code.dense` | The zero-one indicator in the chosen field |
| What is the rank across a cut? | `Code.cutRank`, `Code.cutBlocks` | The integer rank, or also the state partition and an identity minor |
| How are the symbols encoded? | `Code.digits`, `Code.symbolDigit` | All mixed-radix words or a single local label |
| What does a prefix reveal? | `Digits.prefixSymbol`, `Digits.wordIndex` | The symbol at the end of the prefix or the full word index |
| What is the spectral value? | `Code.value`, `Code.spatialValue`, `Code.bounds` | Planar or spatial evaluation, or deterministic bounds in any dimension |
| What does extrusion cost? | `Code.extrudedValue`, `Code.extrudedBounds` | The original value plus $\log_2 |C|$ times the sum of segment lengths |
| How can I build explicit copies? | `Code.repeated` | Repeated registers in copy-major order, with the original number of words |

Use `Alphabet.cyclic(n)` for one cyclic factor. Use `Alphabet.product` for a product of cyclic factors with the final factor varying fastest. Keep the factor slice alive while the alphabet or any code referring to it is in use. `Code.generate` takes a flat generator table in row-major order, then an offset and a cap on the number of words. An empty generator table gives a singleton.

`Code.cutRank` computes $|\pi_S C|\,|\pi_{S^c} C| / |C|$ without a dense tensor. `cutBlocks` joins words with a common projection on either side. Each component is a rectangular all-ones block. The word indices in `representatives` give both the rows and columns of an identity minor. `CutBlocks.verify` checks every possible pair by testing membership of the glued word. This independent check is quadratic in the number of words. Computing the partition uses two projection tables and a disjoint-set forest.

For coordinate $j$ after prefix $S$, fix the first word and collect all symbol differences at $j$ among words matching that prefix. The distinct differences form $K_j=\pi_j\ker\pi_S$. For an observed symbol $x$, the digit counts $h\in K_j$ for which $x+h$ has a smaller packed index than $x$. This rule also works in an affine coset. `Digits.verify` checks the projection ratios, local labels, all prefixes and the full inverse.

## Numerical scope

The counts, labels and incidence tests are integer computations. The angular and Gaussian routines use `f64`. In two and three dimensions, `.cut` integrates logarithmic cut ranks and `.greedy` integrates projection increments. In any fixed dimension, `bounds` uses the symmetrized cut integrand as a support function. Its two endpoints bound the expectation in real arithmetic. Rounding is not directed. Dimension zero produces zero. See [Gaussian width](width.md) for tail correction and evaluation budgets.

## Lean coverage

The general results in `AtgCheck.Abelian` use OpenAI's ordinary spectral systems, base extension, label-copy bound and Gaussian limit. The field may have positive characteristic. Positions may coincide and the ambient dimension may be zero.

| Paper | Lean declaration | Content |
|---|---|---|
| A.1 | [gaussian_cut_formula](../verify/AtgCheck/AppAbelian.lean), [cut_rank](../verify/AtgCheck/AppCut.lean) | An affine code's spectral value equals the Gaussian average of its log flattening rank. The quotient by the sum of the two kernels gives a factorization and an identity minor. |
| A.2 | [segment_extrusion](../verify/AtgCheck/AppAbelian.lean), [bounded](../verify/AtgCheck/AppSegment.lean) | Arbitrarily many segment copies yield a long wire with bounded overhead. [Triangularization](../verify/AtgCheck/AppTranslation.lean) and [character cancellation](../verify/AtgCheck/AppCompensate.lean) work in every characteristic. |
| A.3 | [zonotope_extrusion](../verify/AtgCheck/AppAbelian.lean), [support_price](../verify/AtgCheck/AppZonotope.lean) | Any offsets with the support function of a sum of segments give the same price. Redundant endpoint sums cost zero. |
| A.4 | [digits](../verify/AtgCheck/AppDigits.lean), [index_digits](../verify/AtgCheck/AppOrdinal.lean), [packed_number](../verify/AtgCheck/AppPacked.lean) | The abstract digit bijection, the numeric convention used by Zig and prefix recovery for every order |
| A.5 | [projection_order_formula](../verify/AtgCheck/AppAbelian.lean), [gather_digits and send_digits](../verify/AtgCheck/AppCode.lean) | Two opposite digit transports yield matching limits. [Submodularity](../verify/AtgCheck/AppGreedy.lean) and [symmetric_support](../verify/AtgCheck/AppSupport.lean) justify the support oracle. |

[Generated cases](../tools/appendix_cases.zig) export an affine example from the Zig implementation. Lean checks the actual words, integer digits, decoder, state labels, block representatives and rank over every field. [Mutation tests](../tools/appendix_mutations.py) change individual outputs and require a rejection on the expected proof line. The general results concern the mathematical definitions. The generated examples check particular program runs. Neither proves the Zig compiler, all possible runs or floating-point roundoff.

[All results](results.md) · [Verification](verification.md)
