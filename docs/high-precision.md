# High-precision lower bounds

[Theorem 6.1](../verify/AtgCheck/HighBound.lean) controls the cost of approximating a product of shared labels. With scale $N$, a fixed set of terminals $S$ and a linear bound on the total label bits, the conclusion is

$$
w(Y) \le c + \Delta(S) z + \varepsilon N .
$$

Here $c$ is an upper bound tested at every normalized terminal price. For absolute error alone $z = 0$. For an additional error divisible by an even radix, $z=\log_2(2+h)$, where the small error has denominator dividing $D^h$. The size of the divisible error is unrestricted.

**Precision matters.** Lean proves that for each positive tolerance there exist a sufficient precision rate and a minimum scale. The theorem does not specify numerical values for either threshold. The [asymptotic proof](../verify/AtgCheck/HighAsymptotic.lean) works along subsequences and removes the extra term when $z=o(N)$.

## Build the integer profile

The subset table is indexed by masks. Bit zero denotes terminal 0. For points at 0, 2 and 5, the width of mask 3 is 2, and that of mask 7 is 5. The example uses exact rational widths, a cost of 81/2 and denominator exponent 255.

```zig
const std = @import("std");
const atg = @import("atg");
const Q = atg.Rational;

test "integer profile" {
    const a = std.testing.allocator;
    const w = try atg.high.line(a, &.{ Q.zero, Q.int(2), Q.int(5) });
    defer a.free(w);
    const H = try atg.high.blockSize(w, try Q.init(1, 2));
    var p = try atg.high.plan(a, w, &.{ 0, 0, 0, 160, 0, 2, 7, 56 }, .{
        .scale = 350,
        .block = H,
        .cost = try Q.init(81, 2),
        .denominator = 255,
    });
    defer p.deinit();
    try std.testing.expectEqual(80, H);
    try std.testing.expectEqual(4, p.copies);
    try std.testing.expectEqual(3, p.selector);
    try std.testing.expectEqual(40, p.arms[3].demand);
    try std.testing.expectEqual(6, p.arms[3].supply);
    try std.testing.expectEqual(Q.int(153), p.target_price);
    try std.testing.expectEqual(try Q.init(361, 8), p.price_bound);
}
```

The profile has $n=\lfloor N/H\rfloor$ copies. For each subset $P$, the target takes $\lfloor B_P/n\rfloor$ bits from the combined alphabet with $B_P$ bits. Each positive-width supply arm takes $\lceil c/(n\Delta(P))\rceil$ bits. The selector has $\lceil z/n\rceil$ bits. With $h=255$ and $n=4$, two bits per copy fall short because $2^8<257$. The generated Lean checks include this boundary.

- `high.capacities` accepts an `atg.Target` and returns the payload table for `plan`. It multiplies dimensions with [multiprecision arithmetic](wide.md) before taking integer logarithms. Free the table with the same allocator.
- `Profile.pull` reads a binary word for each incident mask and returns the label digits at one terminal. Use the same target that supplied the capacities. Each word contains all copies, most significant bit first. Digits for nonincident labels are zero.
- `high.distortion` returns the maximizing subset and ratio for a supplied ordinary width table. The caller supplies the underlying price. A monotone table alone cannot establish that such a price exists.

The width and payload tables each have $2^{|S|}$ entries. The exact rational type uses signed 128-bit numerators and denominators. Widths for other geometries can be supplied when representable. A finite profile with `p.expensive()` only detects a strict inequality between these constructed prices. A contradiction needs arbitrarily accurate approximants on an unbounded family.

## Proof map

| Step | Checked result |
|---|---|
| Relabel repeated endpoints and select coordinates | [HighTarget](../verify/AtgCheck/HighTarget.lean) |
| Construct an integral direct sum and recover each arm | [HighSupply](../verify/AtgCheck/HighSupply.lean) |
| Match the maximizing distortion test and bound the Euclidean supply | [HighPrice](../verify/AtgCheck/HighPrice.lean) |
| Bound all three integer parameters and extract a recurring profile | [HighProfile](../verify/AtgCheck/HighProfile.lean) |
| Apply [Lemma 6.2](lifting.md) and discharge OpenAI’s `Copy.High` | [HighBound](../verify/AtgCheck/HighBound.lean) |
| Check the floor and ceiling using integer powers | [HighRounding](../verify/AtgCheck/HighRounding.lean) |

[Documentation](README.md) · [Verification](verification.md)
