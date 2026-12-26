# Fixed-degree ports from cube exclusion

Section 10 needs arbitrarily many ports, a fixed degree, and a uniform bound on the ratio between two mean squared distances. The numerator averages over all ordered pairs of ports. The denominator averages over directed arcs, counting repeated edges separately.

[Family.lean](../verify/AtgCheck/Family.lean) proves all three properties for the modular prices used by OpenAI. It also proves connectedness and absence of loops. The construction here uses binary products, swaps and shears. The paper derives the same graph requirements using a Grassmannian.

## Sizes and a finite replay

```zig
const std = @import("std");
const ports = @import("atg").poincare;

test "a size certificate and a reversible edge" {
    const p = try ports.Parameters.init(3, 4);
    const a = try p.sizes(7);
    const b = try p.sizes(8);
    try std.testing.expectEqual(115, p.levels_log);
    try std.testing.expectEqual(a.degree, b.degree);
    try std.testing.expectEqual(a.bound, b.bound);
    try std.testing.expectEqual(1, try a.degree.bit(115));
    try std.testing.expectError(error.Overflow, a.vertex.small());

    const h = try ports.Power.init(2, 2, 2, 2);
    const g = try ports.Graph.init(h, 2, 7);
    var vertex = [_]u1{0} ** 225;
    var label = [_]u1{0} ** 12;
    var stack: [7]usize = undefined;
    label[1] = 1;
    const original = vertex;
    try g.step(&vertex, &label, &stack);
    try std.testing.expect(vertex[0] != original[0]);
    try g.step(&vertex, &label, &stack);
    try std.testing.expectEqual(original, vertex);
}
```

`Parameters.init(k,g)` records the hypothesis that every modular cube placement has a pair whose squared-distance error exceeds $2^{-g}$ on the unit scale. It accepts the dimension of the **excluded** cube. In the notation of the paper this is one greater than the current flat dimension. The theorem is conditional. No test on a finite set of metrics establishes that hypothesis.

In `sizes(m)`, `vertex` is the address width, `degree` is the label width, and `bound` is the base-two logarithm of the Poincaré constant. `Affine` stores $c\,2^h+a$, and `Width` allows a second exponential. Both expose checked conversion to a machine word. `Affine.bit` reads a bit directly, including a borrow across a long run of zeros.

`Power.init(k,l,s,r)` builds an internal graph on $r\,2^{ks}$ bits with $r+s(k+l)$ label bits. `Graph.init(h,t,m)` adds $m$ layers of length-$t$ walks and the final double cover. For the calibrated sizes even a single vertex exceeds machine memory. The example exercises the identical edge rules at reduced sizes. Arbitrary reduced instances can fail to be connected or to satisfy the uniform bound.

## Why the degree can stay fixed

1. [StrictGain](../verify/AtgCheck/StrictGain.lean) compares the mean distance squared with the sum of the coordinate energies. Swaps balance those energies, and shears mix the endpoint with a spare coordinate. A near equality would give a nearly isometric cube. The strict factor depends only on the excluded dimension and the tolerance.
2. [SparseFamily](../verify/AtgCheck/SparseFamily.lean) builds the internal graph recursively. Of $2^l$ equal blocks of labels per coordinate, the last two perform a shear and a swap. The remaining blocks descend to the corresponding child. At a leaf the operation is XOR.
3. [WalkEnergy](../verify/AtgCheck/WalkEnergy.lean) uses the complete CAT(0) hull of the input price. Predicting a walk endpoint from its start by its barycenter gives a telescoping variance bound. A fixed length $t$ of the lazy walk changes the Poincaré bound from $\gamma$ to at most $6+12\gamma/t$.
4. [Shuttle](../verify/AtgCheck/Shuttle.lean) and [Cloud](../verify/AtgCheck/Cloud.lean) replace each old vertex by a copy of the internal graph. Half the labels remain inside. Each other label follows a walk encoded in the port and toggles its direction bit. The reverse traversal reads the same involutions backwards. The endpoint distribution is exact, including repeated edges.
5. [Crossing](../verify/AtgCheck/Crossing.lean) adds a binary coordinate. Every edge changes that bit. Half the labels only flip it. Testing the inequality on a real line rules out disconnected components.

## Explicit sufficient sizes

Write $a=7+4k+g$, $l=2a+3$, $s=2^{4a+k+20}$, $r=2+s(2k+l)$, $t=2^{ks-2}$. For layer count $m$, the number of vertices, degree and common bound are

$$
2^{1+mr2^{ks}},\qquad 2^{4+(3k+2l)s},\qquad 64t.
$$

[WalkScale](../verify/AtgCheck/WalkScale.lean) proves sufficiency via Bernoulli’s inequality. [PortSizes](../verify/AtgCheck/PortSizes.lean) proves the factored sizes and exact path padding. [Generated checks](../tools/poincare_cases.zig) feed Zig’s coefficients and selected edge endpoints to Lean. The proof covers the mathematical construction. The generated examples check those executions of the Zig memory operations.

## Returning to the initial degree

If $d,c$ are the logarithms of the degree and bound, start at degree $2^{d+1}$. The two ordered tie systems have mass one per pair. An arc has relative mass $|V|/(2|A|)$ for vertex and label sets $V,A$. [PortSupply](../verify/AtgCheck/PortSupply.lean) proves the template condition with $J=4\cdot 2^c$ and constructs a common finite menu using $J'=8\cdot 2^c$.

`poincare.Block.init(p)` gives a sufficient number $64(d+c+7)$ of shrinks. Each step changes the logarithm of the degree from $u$ to $9+2\cdot2^u+2u$. Let $U$ be the final value, and $v$ the bit width of one port. Choosing $U$ layers gives order $2^{1+Uv}$. Multiplying the last subdivision by $2^{1+U(v-1)}$ reaches this order exactly. `Block.alignment` evaluates these exponents for small inputs.

[Refresh](../verify/AtgCheck/Refresh.lean) and [Dosage](../verify/AtgCheck/Dosage.lean) show that the leading squared-energy coefficient is at most $1/4$ after restoration. Integer rounding, selector widths and corrections contribute separate additive costs. The code computes the schedule symbolically. The finite menu's existence does not enumerate its local restriction maps.

[Finite restoration](ports.md) · [Six-point wiring](shrink.md) · [Documentation](README.md)
