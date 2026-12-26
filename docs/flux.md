# Boundary flux

Lemma 7.1 starts with a tensor whose entries are 0, 1 or −1. A set of incoming legs is *determining* if every possible tuple of incoming symbols occurs at exactly one nonzero entry. Its inverse table recovers that entry and its sign.

## Find the best rule

For each determining set $J$, put

$$
v_J = \sum_{i\in J} (\log_2 d_i) x_i.
$$

Here $d_i$ is the size of leg $i$ and $x_i$ its location. In direction $g$ the largest possible contribution is $\max_J \langle v_J,g\rangle$. The resulting flux is exactly the normalized mean width of the set of vectors. [OptimalFlux.lean](../verify/AtgCheck/OptimalFlux.lean) proves that a maximizing choice is locally constant away from finitely many walls. It chooses one representative for each distinct vector, including when multiple sets give the same vector.

For example, a signed parity tensor on three bits has three determining pairs. At the vertices of a unit right triangle the maximum flux is $1+1/\sqrt 2$.

```zig
const std = @import("std");
const atg = @import("atg");

test "find the incoming legs and decode their symbols" {
    const a = std.testing.allocator;
    var b = try atg.Tensor(i64).fromSlice(a, &.{ 2, 2, 2 },
        &.{ 1, 0, 0, -1, 0, 1, 1, 0 });
    defer b.deinit();

    const sites = [_]atg.Point{ .{ 0, 0 }, .{ 1, 0 }, .{ 0, 1 } };
    var p = try atg.flux.optimize(2, a, b, &sites, .{});
    defer p.deinit();
    const j = try p.best(.{ 1, 1 });
    try std.testing.expectEqualSlices(usize, &.{ 1, 2 }, p.catalog.choices[j].legs);
    const hit = try p.catalog.decode(j, &.{ 1, 1 });
    try std.testing.expectEqual(3, hit.index);
    try std.testing.expectEqual(-1, hit.sign);

    var plan = try atg.boundary.Plan.optimal(a, b, &sites, .{});
    defer plan.deinit();
    try std.testing.expectApproxEqAbs(1 + @sqrt(0.5), plan.flux, 1e-12);
    try std.testing.expectApproxEqAbs(try p.value(a), plan.flux, 1e-12);
}
```

## Select the API

| Operation | API |
|---|---|
| Enumerate the determining sets once, independent of geometry | `flux.Catalog.init` |
| Find a maximizing set and its inverse | `flux.optimize`, then `incoming` |
| Compute the integrated optimum in dimensions 1 through 3 | `value` |
| Bound the integrated optimum in any positive dimension | `bounds` with [Gaussian quadrature](width.md) |
| Build a planar decoder for a maximizing rule | `boundary.Plan.optimal` |
| Use a specified planar rule | `boundary.Plan.init` or `gaussian.flux` |

The exhaustive search checks that each partially projected word occurs equally often. This is necessary for a bijective extension. It skips legs of size one because their only symbol carries zero bits. A complete search with no determining set returns `error.NoDeterminingSet`. A search interrupted by `max_nodes` or `max_decoder_entries` returns an explicit budget error. The number of choices can grow exponentially. Each returned table has one slot per support element.

The enumeration, indices and signs are exact. Geometry uses `f64`. The quadrature bounds describe discretization and tails in real arithmetic. They do not include machine rounding error. Every determining set has total weight $\log_2|\mathrm{supp}(b)|$, so centering all sites at one anchor preserves the winning choices and the width.

## What Lean proves

[FluxBound.lean](../verify/AtgCheck/FluxBound.lean) supplies OpenAI’s full `Copy.Flux` and `Copy.AngularLaw` interfaces. The boundary estimate covers real and complex scalars, arbitrary positive finite dimension, and both error models. Its thresholds work uniformly when the number of legs, the alphabets and the exceptional walls vary. These are existential thresholds.

1. [FluxMidpoint](../verify/AtgCheck/FluxMidpoint.lean) combines exact signed support preparation at the poles with a doubled placement of the approximation.
2. [FluxIdentity](../verify/AtgCheck/FluxIdentity.lean) proves exact recovery and [FluxRecovery](../verify/AtgCheck/FluxRecovery.lean) bounds error amplification. Each simultaneous copy tests only locally available symbols.
3. [DiscreteFlux](../verify/AtgCheck/DiscreteFlux.lean) cancels all returned shared labels using [Theorem 6.1](high-precision.md).
4. [FluxLimit](../verify/AtgCheck/FluxLimit.lean) bounds the error of choosing finitely many directions and a finite pole distance.

The generated `FluxCheck` cases also verify both inverse identities for the three parity decoders and the correction of the negative sign. The Zig suite compares all 255 nonempty binary supports on three legs with direct projection checks.
