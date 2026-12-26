# Communication over several rounds

The input to [`rounds.zig`](../src/rounds.zig) is $b=\log_2 h$, where the paper takes $h$ through powers of two. It can describe $V=2^h$ without allocating $h$ bits.

## Finite checks

This example attains the cut limit in (10.8). With $h=2^{100}$ and $S=384$, the allowed cut width is $384/8=48$ bits. The two graph blocks send 96 active bits, 48 padded cut bits and 3 bits of records.

```zig
const std = @import("std");
const r = @import("atg").rounds;

test "the equality case is admissible" {
    const blocks = [_]r.Block{
        .{ .size = 128, .active = 80, .cuts = 31, .records = 1 },
        .{ .size = 256, .active = 16, .cuts = 17, .records = 2 },
    };
    const t = try r.communication(100, .{ .numerator = 193, .shift = 1 }, &blocks);
    try std.testing.expectEqual(147, t.messages);
    try std.testing.expect(r.Exponent.cuts.saves(100, 48, 384));
    try std.testing.expect(!r.Exponent.cuts.saves(100, 49, 384));
}
```

Use `Block.fromRepacking` to sum the actual padded widths of a block's [repacking audits](repack.md). Charge a shared string once. The check covers active bits against the final dyadic load, total cuts against $S h^{-0.03}$, each block's metadata against $S_i h^{-0.07}$, and total communication against $X_*+S h^{-0.01}$.

`Exponent.fits` and `Exponent.saves` compare nonnegative 128-bit values with a positive or negative power of $h$. For example $x\le y h^{-0.03}$ is equivalent to $x^{100}2^{3b}\le y^{100}$. The comparator stores the significant limbs and keeps the shift separate. `Exponent.ceiling` returns the least integer above or equal to a positive fractional power. It returns an overflow error if that integer exceeds 128 bits.

## Asymptotic certificate

Suppose each round consumes at most $L$ high bits. Suppose also that base counts, maximum loads and expression tree sizes grow by factors of at most $2^L$ per round. Set `growth` to $L$. Use `fixed` for a logarithmic bound on all constant factors, including the product of the exception coefficient and the initial bundling constant. Set `logs` to the degree of the whole polylogarithmic factor. The replica exponent $K$ must exceed the polynomial degree of the additional work for headers.

```zig
test "a symbolic threshold for eleven rounds" {
    const p = r.Assumptions{
        .growth = 37, .fixed = 300, .logs = 2,
        .header_degree = 5, .replicas_power = 6,
    };
    const b = try p.minimum(11);
    const plan = try p.calibrate(b);
    try std.testing.expectEqual(836000, b);
    try std.testing.expectEqual(11, plan.rounds);
    try std.testing.expectEqual(41430, try plan.available(10));
}
```

The sufficient rate is $a=1/(2000(L+1))$. `minimum` computes a sufficient lower bound for $b$ for these inequalities. `calibrate` returns logarithms of the bundle size, high domain, padding, digit levels and key capacity. `permits` checks the bits required by a [halving schedule](halving.md). The user-supplied structural bounds must hold throughout the run. The example uses illustrative constants.

| Proof | Scope |
|---|---|
| [RoundGrowth](../verify/AtgCheck/RoundGrowth.lean), [RoundHigh](../verify/AtgCheck/RoundHigh.lean) | Positive rate, surviving high indices, bases, loads and tree growth |
| [RoundGraph](../verify/AtgCheck/RoundGraph.lean), [RoundCut](../verify/AtgCheck/RoundCut.lean) | Per-graph incidence estimates and asymptotic cut bound over all rounds |
| [RoundTraffic](../verify/AtgCheck/RoundTraffic.lean), [RoundMessages](../verify/AtgCheck/RoundMessages.lean) | Metadata, work under the stated operation counts and total traffic |
| [RoundPrecision](../verify/AtgCheck/RoundPrecision.lean) | Composition of the weighted substitution inequalities using OpenAI's `Near.sum` |
| [RoundPaths](../verify/AtgCheck/RoundPaths.lean), [RoundDigits](../verify/AtgCheck/RoundDigits.lean) | Path count given unique encodings, dictionary size, digit depth and exponent limit |
| [RoundCompare](../verify/AtgCheck/RoundCompare.lean), [RoundLimits](../verify/AtgCheck/RoundLimits.lean) | Exact integer comparisons, including a fractional final load |
| [Generated examples](../tools/rounds_cases.zig) | Selected outputs of Zig's limb arithmetic and symbolic sizes |

[Conditional acceleration](acceleration.md) · [Documentation](README.md)
