# Two-error bounds and signed tile boundaries

Theorem 8.1 bounds the saving in spectral price when a shared product Y is replaced by Z. Write $Y=Z+L+G$. The Frobenius norm controls L. Divisibility controls G, whose entries may be arbitrarily large. With $Z$ on the $D^{-B}$ grid and $G$ divisible by $D^Q$, put

$$
a=\log_2(1+3\lVert L\rVert_F/\lVert Y\rVert_F),\qquad
b=B/(B+Q),\qquad t=1-a-b.
$$

For $t>0$, the saving times t is at most $aK_L+bK_G+\Delta(S)H(t,a,b)$. Each K is the positive part of the excess price over Y. In the absolute-only mode take G and b equal to zero. Use [bounds.Budget](../src/bounds.zig) to compute a lower bound from excess estimates or the coarser geometry-only estimate. [Geometry and stability](width.md) covers tensor powers and the largest summand in Corollary 1.2.

## Decode a nonzero syndrome

A tile carries one symbol for each label. Every check sums its incident symbols modulo the label's alphabet size. The right hand sides of those checks form the syndrome. Choosing one pivot port per label leaves the other exterior ports as inputs. The syndrome and those inputs determine every tile and all remaining exterior symbols.

```zig
const atg = @import("atg");
const std = @import("std");

test "one tile with two ports and six symbols" {
    const p = try atg.tiling.Plan.init(.{
        .sites = 2,
        .labels = &.{.{ .sites = &.{ 0, 1 }, .dim = 6 }},
    }, 1, 1);
    const rhs = [_]usize{ 3, 4, 1, 5, 2, 2, 0, 1 };
    const input = [_]usize{ 1, 5, 3, 4, 2, 5, 4 };
    var inside: [1]usize = undefined;
    var outside: [14]usize = undefined;
    try p.decode(&.{1}, &rhs, &input, &inside, &outside);
    try std.testing.expectEqual(4, inside[0]);
    var check: [8]usize = undefined;
    var recovered: [7]usize = undefined;
    try p.record(&.{1}, &inside, &outside, &check, &recovered);
    try std.testing.expectEqual(rhs, check);
    try std.testing.expectEqual(input, recovered);
}
```

[Plan](../src/tiling.zig) borrows the label and site arrays. It uses one direction per port and one extra direction mapped to the origin. With m ports and side R, the centers have $R^{m+1}$ positions. The checks have $(R+1)^{m+1}$ positions, including those with no interior leg. This full box uses more exterior legs than the sparse [planar box](../src/box.zig). It supports repeated locations, repeated ports, singleton alphabets and any number of copies.

- `shape()` gives the lengths of the four buffers. Keep output buffers disjoint from each other, inputs and the borrowed configuration.
- `plug(i, .{ .tile = t })` translates the tile by the unit vector of port i. Unused checks in lexicographic order are the exterior slots for this port. `unplug` counts translated positions in a prefix, so the grid needs no incidence table.
- `decode` visits internal symbols in descending order of the pivot coordinate and solves the remaining pivot slots last. Subtraction in a cyclic group works for composite alphabet sizes.
- `tiling.Placement(d)` projects lattice positions into any positive dimension. `pivots` takes the first maximizer, even on a wall. The closed form in `score` sums incoming positions without visiting every check. `integral` gives the normalized Gaussian integral through dimension three. `integralBounds` uses the [deterministic grid](width.md#arbitrary-dimension) and floating-point arithmetic. The integrated score is the charge of the target times `p.scale()`.

## Compute the two discarded parts

[graded.Plan](../src/graded.zig) accepts a complete binary ideal table and three sparse dyadics per entry. The arrays and their digit buffers must remain unchanged until evaluation finishes. Use `null` in place of the grid when G is identically zero and only a norm estimate is needed.

```zig
const atg = @import("atg");
const std = @import("std");

test "separate a small term and a large divisible term" {
    const a = std.testing.allocator;
    var v = atg.graded.Entry{};
    defer v.deinit(a);
    try v.low.add(a, .{ .m = 1, .exp = -5 }, false);
    try v.high.add(a, .{ .m = 1, .exp = 32 }, false);
    try v.z.add(a, .{ .m = 1, .exp = 0 }, false);
    try v.z.append(a, v.low, true);
    try v.z.append(a, v.high, true);
    const rows = [_]atg.graded.Row{.{ .one = true, .value = v }};
    const p = try atg.graded.Plan.init(a, &rows, 3, 1, v.low, .{ .B = 5, .Q = 32 });
    var out = try p.evaluate(a, &.{ 0, 0, 0 }, 16);
    defer out.deinit(a);
    try std.testing.expect(out.value.high.divisible(1));
    try std.testing.expect(try out.value.low.small(a, 1));
    var total = try out.value.total(a);
    defer total.deinit(a);
    try std.testing.expectEqual(atg.Dyadic.one, try total.toDyadic());
}
```

The plan checks $\sum L_i^2 \leq \epsilon^2 |\operatorname{supp} Y|$ and all entry identities. It computes inclusive cutoffs from strict inequalities on the number j of low factors and k of divisible factors. For power n and requested precision q they are

$$
2^j < 2^q(1+3\epsilon)^n,\qquad k(B+Q)<Bn+q.
$$

The first failed inequality determines where a word goes. A term with too many L factors joins the norm error even if it also has many G factors. Thus the sum over the remaining slots still includes the cancellation in $Z+G$. The bound on the low part is relative to the **whole** ideal tensor in Frobenius norm. The example has only one entry.

The implementation stores reachable count pairs up to the supplied state limit. The exact power used to compute the cutoff may still grow large. Coefficients use [sparse dyadics](wide.md) with checked exponents. Lean allows any even radix in Theorem 8.1. The exact power evaluator uses radix two.

## Choose signs without enumerating all maps

[tiling.bucket.choose](../src/tile_bucket.zig) takes distinct words in the unshared internal legs and signed 64-bit coefficients. A common dyadic scale can be applied after contraction. `Choice` owns its syndrome and sign flips. Release it with `deinit()`.

1. At each check without an exterior leg, keep a symbol class with the least squared mass. At every other check a free exterior symbol makes each right hand side equally frequent.
2. Group surviving rows by their internal contribution to the syndrome. Pairs in different groups cannot contribute to the same output.
3. Assign each cross term to the last leg and symbol where its two words have different sign factors. Choose each local sign to make the sum of cross terms assigned to it nonpositive.
4. `Choice.reduced` is the sum of squares over the groups after cancellation. Multiplying by the number of solutions of the homogeneous exterior checks gives the full squared norm. The code compares the reduced value with the successive integer quotients of the original energy, avoiding that potentially huge multiplier.

`Choice.at` evaluates the contracted error for one exterior word. `bucket.ideal` decodes the corresponding entry of the signed ideal boundary, returning zero off its support. The algorithm limits the number of rows, syndrome cells and pairs. Its sign selection can be quadratic in the row count and uses 256-bit integer sums. A failed resource check does not disprove existence.

## Lean proof and scope

| File | Result |
|---|---|
| [CheckIdeal](../verify/AtgCheck/CheckIdeal.lean) | Bijection for every pivot choice, a signed boundary, and its support |
| [CheckNoise](../verify/AtgCheck/CheckNoise.lean) | A common choice of signs and checks with the required error bound, using OpenAI’s mean-square lemma |
| [TileFlux](../verify/AtgCheck/TileFlux.lean) | A linear offset and the total charge after integration |
| [VolumeFloor](../verify/AtgCheck/VolumeFloor.lean) | The uniform volume estimate obtained from the boundary theorem |
| [SharpBound](../verify/AtgCheck/SharpBound.lean) | A three-letter graded expansion, Kraft weights, Theorem 8.1 and its parity and trace consequences |
| [Accuracy](../verify/AtgCheck/Accuracy.lean) | The chosen flat discharges the remaining assumption. This gives (1.1), Theorem 8.3, the equality cases and a single probability measure in Corollary 8.4. |
| [Coordinate](../verify/AtgCheck/Coordinate.lean) | Corollary 8.5 for all opposite unit vectors, including a uniform threshold for the square-root estimate |

The proof of the sign choice uses averaging. The finite algorithm above chooses signs directly. The Lean tests reconstruct a modulo-six instance and check a graded power from Zig. They do not prove that every execution of the decoder or sign algorithm realizes the Lean definitions.

[Documentation](README.md) · [Verification](verification.md)
