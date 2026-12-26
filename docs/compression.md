# Circuit compression and verification

[Import the library](getting-started.md#use-atg-zig-in-another-project) and run the snippets in a Zig test. Use `atg` for the imported module and `const a = std.testing.allocator;` for the allocator.

## Generate contraction stages

For a finite [Network(K)](../src/network.zig), `plan(a)` returns the elimination order and the number of entries in each intermediate table. Planning requires no intermediate coefficient tables. `contractLimited(a, max_ops)` returns `error.OperationBudgetExceeded` if the bound on additions and multiplications exceeds the budget. The chosen scalar and index types must accommodate the computation.

Use [compress](../src/compress.zig) for trivalent programs, where each gate has at most three binary indices. This example eliminates four bits and returns four times the identity matrix.

```zig
const network = atg.program.Program{
    .bits = 6, .pins = &.{ 4, 1 },
    .gates = &.{ .equal(4, 2), .equal(2, 1), .equal(0, 0), .pin(3, 1) },
};
var plan = try atg.compress.Plan.init(a, network);
defer plan.deinit();
try plan.verify(a);
var result = try atg.compress.finish(a, plan, 1);
defer result.deinit();
```

Let n be the number of bits plus the number of gates plus one. `Plan.init` evaluates at most 16n² local summands. If r internal bits remain, `Terminal` generates 2^r terms. The last argument to `finish` caps that count. Checking every entry and materializing the output incur additional costs. See [planning guarantees](coverage.md#planning-guarantees).

## Search for an exact replacement

[accelerator](../src/accelerator.zig) searches for a program with zero correction and zero numerical errors. Continue with `network` from the previous example.

```zig
var best = try atg.accelerator.search(a, network, .{ .orders = 8 });
defer best.deinit();
try best.verify(a, network);
var output = try best.evaluate(a);
defer output.deinit();
```

In `zig build demo`, the arithmetic operation bound falls from 50 (`before`) to 4 (`after`). The initial search evaluates the original circuit, so reuse the result for subsequent calls. If the bound does not improve, the result retains the original circuit.

`accelerator.conditional` distinguishes an explicit assumption of Theorem 9.1’s premises from tests on a finite sample of metrics. It returns a replicated circuit only when the size and exponent checks pass. See [conditional replication](coverage.md#conditional-replication).

## Allow nonzero errors

This example keeps one identity matrix out of four terms. See [finite compression](finite-acceleration.md) for dyadic sums, correction certificates, rewiring and self-reference.

```zig
const c = atg.certified;
const terms = [_]c.Term{
    .{ .program = c.identity },
    .{ .program = c.ones },
    .{ .program = c.identity, .exponent = 1000 },
    .{ .program = c.ones, .exponent = -1001 },
};
const budget = try c.Budget.theorem(1, 1, 0, 0);
var witness = try c.search(a, &terms, budget, 16);
defer witness.deinit();
try witness.verify(a, &terms, budget);
```

### Interpret the certificate

In the [demo](../examples/demo.zig), $I$ is the two-by-two identity and $J$ is the two-by-two matrix of ones.

$$
R = I + J + 2^{1000} I + 2^{-1001} J
$$

The retained term is $I$. The certificate accounts for the other three terms.

| Component | Value | Check |
|---|---|---|
| Correction $C$ | $J$ | Factor it into functions local to the terminals and bound its spectral price. |
| High error $G$ | $2^{1000} I$ | Each entry is an integer multiple of $2^{1000}$. |
| Low error $L$ | $2^{-1001} J$ | Each entry has absolute value at most $2^{-1000}$. |

The check establishes $R-I=C+G+L$ entry by entry.

## Inspect circuits

- **Sections 9–15.** [pipeline.run](../src/pipeline.zig) compares direct contraction against cutting and reconnecting specified internal wires. It checks every entry between consecutive stages and recovers the identity. `Control.descriptor` derives signed settings from messages and random-access machine (RAM) traces. `Advice.order` uses distances and loads to schedule work.
- **Section 17.** [circuit.audit](../src/circuit.zig) computes every entry of a two-phase circuit by matrix multiplication and by summing memory paths. `target_matches` reports agreement with (17.1). `inspectEncoded` checks digit splits and masks for E and F, path lengths and finite hypotheses. See the tests in each source file for examples.

[Documentation](README.md) · [Project overview](../README.md)
