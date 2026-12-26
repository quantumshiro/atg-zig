# Compression through rail recovery

Sections 9–15 combine computation on trivalent networks with two kinds of error. The wide path uses signed binary digits for intermediate contractions, descriptor sums, correction tensors and path counts. An exponent can be as large as an `i64` permits.

## Replay the stages of a program

```zig
const atg = @import("atg");
const std = @import("std");

test "compress an equality chain and recover its rails" {
    const a = std.testing.allocator;
    const p = atg.program.Program{
        .bits = 5,
        .pins = &.{ 4, 0 },
        .gates = &.{ .equal(0, 2), .equal(1, 2), .equal(1, 3), .equal(3, 4) },
    };
    var plan = try atg.compress.Plan.init(a, p);
    defer plan.deinit();
    var layers = try plan.layersWide(a);
    defer layers.deinit();

    var id = try atg.rails.identityWide(a, 1);
    defer id.deinit();
    var z = try id.clone(a);
    defer z.deinit();
    try z.shiftInPlace(1);
    var report = try atg.pipeline.runWide(a, 1, z, id, layers.items, 10_000);
    defer report.deinit();

    try std.testing.expectEqual(4, layers.items.len);
    try std.testing.expectEqual(1, plan.last().program.gates.len);
    try std.testing.expectEqual(0, report.recovery.denominator_bits);
    try std.testing.expect(try id.eql(report.recovery.correction));
}
```

Here the original network and the contracted one both compute the identity. In the notation of the paper, $\widehat Z=F=I$, $Z=2I$ and $C=I$. All errors vanish. The layer list borrows its programs from `plan`. The report owns its output.

For approximate layers, use [`pipeline.WideLayer`](../src/pipeline.zig) directly. A cut exposes the two occurrences of an internal bit. Its four rows must total the table $[1,0,0,1]$. Each block carries a multiplicity and a rational fee with the common denominator in [`parameters`](substitution.md). A physical placement can change computation order while preserving the original output labels.

The verifier compares the whole stage to an independent substitution and passes only the retained part to the next stage. The global operation limit charges both evaluations. It counts planned contractions, descriptor products and additions, and visits to substitution rows. The per-layer state limit is separate. These counters exclude memory allocation, scalar bit complexity and equality checks. A dense output still has $4^E$ entries for $E$ rails.

## Check the two error scales

`rails.recoverWide` checks $Z=I+F$. It then splits the two differences using the nearest multiple of the indicated power of two. The following bounds apply to each entry independently.

| Difference | Divisible by | Absolute residual at most |
|---|---|---|
| $Z-\widehat Z-C$ | $2^{100E}$ | $2^{-100E}$ |
| $F-\widehat Z$ | $2^{20E}$ | $2^{-19E}$ |
| $I-C$ | $2^{20E}$ | $2^{-18E}$ |

The last line follows by subtraction. The API also verifies the exact reconstruction. A price bound on $C$ requires a separate argument.

## What Lean proves

[RailSums](../verify/AtgCheck/RailSums.lean) sums at most $2^{800E}$ accepted terms with $|j|\le 100E$. From precision $1000E$ it obtains precision $100E$ with denominator exponent at most $B+100E$. Repeated terms retain their multiplicities.

[RailBarrier](../verify/AtgCheck/RailBarrier.lean) combines this estimate with at most $2^E$ discarded error pairs at precision $20E$. It charges a single common label for summing the corrections and applies the opposite-pair bound of Corollary 8.5. Under these hypotheses, if $B+100E\le E^2$, then for all sufficiently large $E$ the uniform upper bound on the individual correction costs plus the label cost must exceed $2E-\sqrt E$. The bound assumes the accepted terms satisfy the controller and price conditions. It does not infer those conditions from arbitrary hardware.

[Binary](../verify/AtgCheck/Binary.lean) and [BinaryRows](../verify/AtgCheck/BinaryRows.lean) implement a separate sparse arithmetic checker. The kernel checks equality, inequalities, exponent shifts, multiplication, divisibility and residual bounds using signs and integer exponents. `lean_export.recovery` emits both splits and final reconstruction. The generated example has 130 free binary indices and descriptor exponents $\pm 10^{12}$. Lean checks the exported tensors in that example. The separate small controller case recomputes gate tables.

[Verification guide](../verify/README.md) · [Multiprecision](wide.md) · [Documentation](README.md)
