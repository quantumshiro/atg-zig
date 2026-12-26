# Auditing a two-phase tensor circuit

Section 17 prices an entire circuit as one family of tensors. The inputs to Lemma 17.1 include a read pattern, rank and norm bounds, memory sizes and a restriction on where information is available in each phase. A valid instance gets a polynomial certificate at price at most $P-s^{-52}$, where $P$ is the whole-plane price of the target.

Use [`atg.circuit.scale`](../src/circuit_scale.zig) to check large sizes without allocating any matrices. Use [`atg.circuit.inspectComplete`](../src/circuit.zig) to check actual entries, polynomial assignments, paths and route repairs on small instances. The [Lean theorem](../verify/AtgCheck/RouteComplexity.lean) covers sequences with arbitrary smooth controller and follower orders.

## Check a large schedule

For a power-of-two dimension $2^b$, write `bits = b`. A multiplicity repeats a factor or an output step. Here the memory has $N=2^{100}$ **bits**, the two phases have $2^{59}$ reads each and $s=J=2^{30}$.

```zig
const std = @import("std");
const scale = @import("atg").circuit.scale;

test "a two-phase circuit schedule" {
    const n = 1 << 100;
    const aux = 1 << 40;
    const count = 1 << 59;
    const params = scale.Parameters{ .log_j = 30, .log_s = 30 };
    const shape = scale.Format{
        .c_bits = n / 4 - aux,
        .d_bits = n / 2,
        .e = &.{.{ .bits = n / 8 }},
        .f = &.{.{ .bits = n / 16, .count = 2 }},
        .aux_bits = &.{aux},
        .outputs = &.{
            .{ .phase = .A, .copy_aux = 0, .count = count, .rank_bits = n - 90_000 },
            .{ .phase = .B, .copy_aux = 0, .count = count },
        },
    };
    const r = try scale.inspect(params, shape);
    try r.verify(params, shape);
    try std.testing.expectEqual(n, try r.memory.total());
    try std.testing.expectEqual(1560, r.exponents.gain);
    try std.testing.expectEqual(2 * count + 2, r.stages);
    try std.testing.expect((try r.event(count)) == .reset_f);
    try std.testing.expect((try r.event(count + 1)) == .reset_e);
    try std.testing.expectEqual(1, (try r.event(count + 2)).read_b);
}
```

The two resets sit between the read clusters. The event index starts at zero and each cluster numbers its reads from one. To check the B-only theorem, set `only_b` to a ratio strictly between zero and one, omit both follower groups and supply only B reads. This case has no resets.

- `r.exponents.gain = 1560` denotes a saving of $2^{-1560}$. Keeping this exponent as an integer avoids floating-point underflow.
- `r.powers.split(bits)` gives the digit widths $u,h,w$ in (17.7). The detour carries $u+h$ bits. The remaining $w$ bits stay on the direct path.
- `rank_bits` is a promised upper bound expressed in bits. A missing value means rank zero. In the example, increasing the A rank exponent by one violates the $s^{-3000}$ fraction. For a uniform bound on a variable product $UV$, use the inner dimension.
- `inspect` returns individual inequalities in `checks`. `verify` recomputes the report, rejects a modified field with `InvalidReport` and returns `UnmetBound` for a failed inequality. Lengths and counts use checked `u128` arithmetic with wider intermediate products.

The report covers sizes and a canonical spacing of output dates. An application still needs actual matrices satisfying the claimed read, norm and rank conditions. The [replay theorems](../verify/AtgCheck/RouteReplay.lean) show exactly how a verified integer summary and a matching circuit give the finite certificate.

## Check the entries of a circuit

A [`Presentation(K)`](../src/circuit.zig) holds rectangular endpoint maps, a memory layout and a list of read steps. The order is A followed by B. Each step names the auxiliary factor copied to the output and holds a table of tied block entries plus an optional factored correction. The slot and masks determine which block is visible.

`inspectComplete(K, allocator, presentation, shared_dimension, schedule)` evaluates four descriptions of the output.

| Evaluation | What it checks |
|---|---|
| `presentation.evaluate` | Direct multiplication with the actual output projections |
| `circuit.paths` | The sum over individual memory histories |
| [`circuit.polynomial`](../src/circuit_poly.zig) | Expansion into products of entry variables, including tied reads and both correction factors |
| [`circuit.routed`](../src/circuit_router.zig) | Sparse proposals, bad-column repairs and the ordered limit of each read and reset |

The controller parameter goes to zero first. A surviving follower pole then causes a failure. `Program.verify` rebuilds each edge and checks the variable index, so equal entries at one assignment cannot conceal a broken tie. Use an exact field to compare tensor entries. The geometric lengths and gap returned by the dense audit use `f64`.

Inspect `result.finite.algebra.target_matches` for equality with the requested shared-label tensor. Check `result.satisfies()` separately for the numeric side conditions, including the fresh rank budget for repairs. The [generated small instance](../tools/circuit_cases.zig) exercises both phases, a correction and two resets. Its tiny memory lets Lean replay the full expansion. It does not have the large-scale size guarantees of the example above.

## What Lean proves

All names below are under `AtgCheck`. Import `AtgCheck.RouteReplay` for the Section 17 chain.

| Result | Scope |
|---|---|
| [`Route.Space.Presentation.baseline`](../verify/AtgCheck/RouteBridge.lean) | Gives the unrestricted circuit certificate at the baseline price $P+1$ and connects it to the Section 16 framework |
| [`Circuit.factors_exist`](../verify/AtgCheck/CircuitImage.lean) | Factors an arbitrary correction through its image with bounded norms |
| [`Route.Space.Presentation.restored`](../verify/AtgCheck/RouteSlices.lean) | Recovers every slice in the original coordinates from the tied variables |
| [`Route.Space.Presentation.two_phase` and `.one_phase`](../verify/AtgCheck/RouteSharp.lean) | Derive finite certificates under explicit scale, access, size and operator hypotheses |
| [`Route.Series.both` and `.alone`](../verify/AtgCheck/RouteComplexity.lean) | Prove the eventual statements at $s=J^\varepsilon$ under the paper's growth assumptions, with polynomial degree, a coefficient bound, bounded assignments and an inverse-polynomial saving |
| [`Route.Dyadic.two` and `.only`](../verify/AtgCheck/RouteReplay.lean) | Specialize the finite result to the integer summaries produced by `scale` |

For $r$ reads the degree is at most $2r+2$. The base-two logarithm of one plus the coefficient mass is at most $2(r+1)(N+1)$. The proof constructs the routes using prime-factor splits, bounds the union of bad columns and charges travel along the paths of Figure 5. It includes the movement of each variable and the cost of each reset. It proves a price bound on the resulting tensor. Identifying that tensor with a specific algorithm's output is a separate obligation.

## Rank and readable blocks

Two earlier results apply to arbitrary shared-label tensors and readable labels.

- [`atg.rank_proof.inspect`](../src/rank_proof.zig) extracts a rational block and a nonsingular minor, checks divisibility and returns the determinant valuation and rank bounds. [`BundleCut.robust`](../verify/AtgCheck/BundleCut.lean) proves Theorem 2.1 for a general complex approximation, deriving the rank product from the labels crossing the cut.
- [`atg.bounds.optimalBlocks`](../src/bounds.zig) chooses the distribution maximizing the block estimate in (4.2). Use `bounds.zero_value` for a zero block and call `deinit` on the returned estimate. [`Readable.copy_law`](../verify/AtgCheck/ReadableBlocks.lean) proves both parts of Corollary 4.1 over arbitrary fields, including distributions assigning zero mass to some labels.

The Lean results concern the mathematical constructions. [Generated cases and mutations](verification.md) check the interface with Zig on concrete data. They do not prove the semantics of the Zig compiler or the floating-point implementation.
