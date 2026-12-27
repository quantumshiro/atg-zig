# atg-zig

A Zig library for experimenting with finite tensor networks from OpenAI’s *Arithmetic tensor geometry* (`paper-1.pdf`, December 9, 2026). **Zig searches for smaller circuits. Lean independently checks selected results.**

## Quick start

With Zig 0.16.0, run a calculation from the repository root. The JSON commands and examples need only Zig.

| Goal | Command |
|---|---|
| Compute a triangle's weight and cut rank | `zig build cli -- price examples/json/triangle.json` |
| Find and verify a smaller circuit | `zig build cli -- compress examples/json/wire.json` |
| Compile and run a digit on a signed RAM | `zig build worker` |
| Inspect the exact result on your input | `zig build cli -- eval examples/json/parity.json` |
| Estimate a controller's resource needs | `zig build cli -- plan examples/json/self.json` |
| [Build a board and check self-application](docs/second-pass.md) | `zig build cli -- self examples/json/self.json` |
| Run the quick checks | `zig build smoke` |

[JSON input guide](docs/cli.md) · [Standalone Zig project](examples/client) · [API reference setup](docs/getting-started.md#browse-the-api)

## Try the demo

Run the longer tour of the paper.

```sh
zig build demo
```

Look for `kept 1/4 terms`. The example keeps one term and records the other three in an error certificate. This counts terms. We have not measured the end-to-end speedup.

[Use atg-zig in another project](docs/getting-started.md#use-atg-zig-in-another-project) · [Find a theorem](docs/results.md) · [Browse the documentation](docs/README.md)

## What works

- **[Compare tensors](docs/comparison.md).** Check both errors at a finite power. Lean proves that the comparison in Definition 5.1 agrees with OpenAI’s order for dyadic tensors.
- **[Compare placements](docs/hilbert.md).** Reconstruct Euclidean coordinates from squared distances and check whether two labeled configurations are isometric.
- **[Bound approximation errors](docs/tiling.md).** Compute the two-error expansion, reconstruct signed boundaries and check price lower bounds. Lean proves the stability inequality and its per-copy consequences.
- **[Plan a contraction](docs/wide.md).** Choose the order in which to sum out internal indices and bound the number of additions and multiplications.
- **[Compress a circuit](docs/compression.md).** Search for shorter wiring that preserves every output. When errors are allowed, generate a certificate for the difference.
- **[Replay compression stages](docs/rail-replay.md).** Track large signed path counts, residuals and divisibility through the final identity.
- **[Restore port wiring](docs/ports.md).** Compile finite lane layouts into port routes and trace every field back to its original wire.
- **[Search for cheaper schedules](docs/chain.md#search-for-a-shorter-execution).** Compare RAM step counts for graph changes, including the cost of replaying discarded terms.
- **[Compile tagged permutations](docs/pipeline.md).** Generate switch settings and inspect how the conditional proof accounts for all heights and the final controller.
- **[Run the controller](docs/feedback.md).** Allocate tasks, route messages and check the identity when the controller reads its own program.
- **[Check both circuits](docs/circuit.md).** Evaluate finite paths and inspect the assumptions behind the asymptotic bounds in Section 17.
- **[Verify results](verify/README.md).** Recompute outputs from gate tables in Lean and check error bounds and correction costs.

## Open problems

- **General compression.** Construct the [necessary correction](docs/platform.md#why-the-two-passes-cannot-be-combined-here) and bound the evaluation cost of each compressed coefficient.
- **Uniform controllers.** Extend the [common board for Boolean functions of the source](docs/platform.md#a-common-board-for-boolean-functions-of-the-source) to arbitrary starting networks and prove the local tests work for every admissible placement.
- **Proof coverage.** Extend the [Zig source proofs](docs/zig-semantics.md) to the circuit compiler, rounding and memory operations.

The library does not guarantee a speedup for every input. See [verification scope and open problems](docs/verification.md) for the assumptions behind Theorem 9.1.

## License

The original code and documentation in atg-zig are licensed under the [MIT + NO CLAUDE License (MITNC-1.0)](LICENSE). Section 2 excludes Anthropic and the other parties it defines. Independent users may choose their own tools for the purposes described in Section 2(c).

The Lean sources in [`verify/vendor/openai`](verify/vendor/openai) remain under the [Apache License 2.0](verify/vendor/openai/LICENSE). See [Lean verification](verify/README.md) for their origin and compatibility changes.
