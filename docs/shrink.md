# Six-point wire substitution

Section 10 splits each old bundle into demands on AB and CD. A common expansion supplies eight new groups. A single placement makes four groups local and sends the other four to the next graph. This page describes the grid, the wiring and the energy account for that step.

## Compute a supply candidate

```zig
const std = @import("std");
const atg = @import("atg");
const Q = atg.algebra.Rational;
const six = atg.energy.six;

test "choose a row from a common rational menu" {
    const a = std.testing.allocator;
    const advice = try atg.grid.Advice.init(
        &six.demand, &six.supply, six.J, try Q.init(63, 32),
    );
    try advice.verify();
    const scale = try advice.scaleFor(12);
    var request = try atg.grid.Demand.init(
        a, &six.demand, &.{ 13, 17 }, advice.denominator, scale,
    );
    defer request.deinit();

    // A,B,C,D,M,N are 0,6,2,8,3,4 on a line. Inputs are squared distances.
    const row = try advice.select(a, &.{ Q.int(36), Q.int(36) }, &.{
        Q.int(4), Q.int(9), Q.int(1), Q.int(16),
        Q.int(16), Q.int(4), Q.int(4), Q.int(25),
    });
    defer a.free(row);
    try std.testing.expect(try advice.contains(row));
    try std.testing.expectEqualSlices(usize, &.{ 1037, 1356 }, request.grid);
    try std.testing.expectEqualSlices(usize, &.{ 295, 221, 246, 1183, 591, 147, 492, 1478 }, row);
}
```

[Advice](../src/grid.zig) computes the common denominator and two rational radii by squared comparisons. It describes the whole finite ball by a membership test. `select` rounds the dual optimizer down for one metric. `Net.init` explicitly enumerates smaller menus. `scaleFor` reserves the requested selector bits. Additional precision and the existence of an expansion impose separate conditions on the scale.

[MassCover](../verify/AtgCheck/MassCover.lean) proves the rounding bound for any finite pair of edge sets. [MassTemplates](../verify/AtgCheck/MassTemplates.lean) applies OpenAI’s bundle price formula and the project’s Lemma 5.10. [MassSix](../verify/AtgCheck/MassSix.lean) proves existence for the six-party layout at every sufficiently large power for a fixed rounded demand, including both errors. [MassLoss](../verify/AtgCheck/MassLoss.lean) bounds the entire supply width including the extra bits for corrections in (10.2).

## Pack a base graph

```zig
test "invert a slot without enumerating replicas" {
    const a = std.testing.allocator;
    const slots = atg.slots;
    const n = try slots.Shape.minimum(2);
    var plan = try slots.Plan.build(a, .{
        .bases = 2,
        .lanes = n,
        .arcs = &.{
            .{ .from = 0, .to = 1, .shift = 1 },
            .{ .from = 1, .to = 0, .shift = 5 },
            .{ .from = 0, .to = 1, .shift = 23 },
            .{ .from = 1, .to = 0, .shift = 71 },
        },
    });
    defer plan.deinit();
    const wire = slots.Wire{ .arc = 3, .lane = 181 };
    const piece = try plan.locate(wire);
    try std.testing.expectEqual(wire, try plan.wire(piece));
}
```

[The slot planner](../src/slots.zig) follows the [packing proof cited in Section 10](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor-appendix.tex). Greedy base colors select one thickness bit per vertex. Greedy tag offsets ensure three distinct output bases. The unconsumed lane coordinates only undergo XOR translations. The image of D can depend on the bundle to which that old vertex was assigned as C. `Plan.image` always uses that assignment.

For degree `d` the packed bundle has `K/4` old AB wires and `3K/4` individual CD wires, with `K = 2^(2d+1) d`. `Shape.minimum` reports how many lanes the packing requires. An unrepresentable explicit lane count returns `Overflow`. The first test of [slots.zig](../src/slots.zig) checks all fields of a three-base graph with two residual lanes and both placements.

## Compile and check a step

For a single call that also checks the histogram and exponent reports, see [Six-point reports](shrink-reports.md).

1. `shrink.Input.init` borrows an [energy layout](../src/energy.zig). It bundles old AB fields, divides them evenly and records the individual CD widths. `toDemand` and `toSource` move individual bit addresses in either direction.
2. Use `Input.rounded` and the corresponding templates to choose a [histogram](../src/histogram.zig) per occurrence. `Row.fromHistogram` reads the resulting eight widths and both weighted counts. `Row.check` checks (10.2) at the selected scale. The caller supplies the term data. Widths alone cannot certify local maps or a tensor identity.
3. [`shrink.compile`](../src/shrink.zig) takes a single layout, which can contain multiple disjoint components. It chooses one placement across that layout, assigns disjoint input and output slots and verifies the energy bound (10.3). `Wiring` borrows the supplied rows. `Wiring.expand` materializes individual arcs subject to a field limit.

The default output degree is `256 K d`. To reach a particular larger degree, call `shrink.compileScaled` with an additional power-of-two multiplier. Each width splits evenly at the final multiplicity. [RefinedSlots](../verify/AtgCheck/RefinedSlots.lean) proves that this preserves the shrink coefficient and updates the variance term. The four slot counts 66, 33, 110 and 132 retain exactly 1023/1024 of each type’s mass. Cyclic empty arcs fill the deficit. With $J'=63/32$ the coefficient of the original squared energy is $1008/1023$. The remaining terms cover the integer splits, the template scale and the sum of squared correction counts. The total can grow on small or heavily corrected instances.

[Balanced](../verify/AtgCheck/Balanced.lean) proves the variance and concatenation bounds. [Subdivide](../verify/AtgCheck/Subdivide.lean) verifies the floor choices, degree total and placement comparison. [ShrinkBound](../verify/AtgCheck/ShrinkBound.lean) derives the global estimate from (10.2) and the balanced groups. The bit-level packing and lane permutation are tested in Zig. [Port restoration](ports.md) describes how the degree can be reduced again.
