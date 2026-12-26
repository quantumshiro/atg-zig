# atg-zig

A Zig library for experimenting with finite tensor networks from OpenAI’s *Arithmetic tensor geometry* (`paper-1.pdf`, December 9, 2026). **Zig searches for smaller circuits. Lean independently checks selected results.**

## Try the demo

Run this from the project root with Zig 0.16.0. The demo only needs the standard library.

```sh
zig build demo
```

Look for `kept 1/4 terms`. The example keeps one term and records the other three in an error certificate. This counts terms. We have not measured the end-to-end speedup.

[Use atg-zig in another project](docs/getting-started.md#use-atg-zig-in-another-project) · [Browse the documentation](docs/README.md)

## What works

- **Plan a contraction.** Choose the order in which to sum out internal indices and bound the number of additions and multiplications.
- **[Compress a circuit](docs/compression.md).** Search for shorter wiring that preserves every output. When errors are allowed, generate a certificate for the difference.
- **[Verify results](verify/README.md).** Recompute outputs from gate tables in Lean and check error bounds and correction costs.

## Open problems

- **General compression.** Derive wiring substitutions from the paper’s uniform cube exclusion hypothesis and prove a shrinkage rate for each stage.
- **Larger circuits.** Extend integer arithmetic beyond 128 bits and implement task distribution and communication in the self-referential circuit.
- **Proof coverage.** Prove that the paper and Lean use equivalent comparisons. Extend verification to rounding and memory operations in Zig.

The library does not guarantee a speedup for every input. See [verification scope and open problems](docs/verification.md) for the assumptions behind Theorem 9.1.
