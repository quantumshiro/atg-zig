# From a cube gap to a port graph

Section 10 uses ports to distribute a large number of incident wires. The Zig interfaces operate at two scales. `restore.compile` builds a finite layout with an explicit routing table. `mesh.Schedule` computes the sizes and selected bits of the much larger graph used in OpenAI’s proof.

## Restore a finite layout

An old base has D incoming and D outgoing slots. The last $\log_2 D$ lane bits become a port number. A base arc becomes one concatenated arc running between its two slots. Each original field follows its own path to that segment and then from the segment to its original destination.

```zig
const std = @import("std");
const atg = @import("atg");

test "restore a degree-16 layout" {
    const a = std.testing.allocator;
    const ones = [_]usize{1} ** 16;
    var arcs: [32]atg.energy.Arc = undefined;
    for (&arcs, 0..) |*e, i| {
        e.* = .{
            .from = i % 2, .to = 1 - i % 2,
            .shift = i % 16, .widths = &ones,
        };
    }
    const old = atg.energy.Layout{ .bases = 2, .lanes = 16, .arcs = &arcs };
    var plan = try atg.restore.compile(a, old, .{});
    defer plan.deinit();
    try plan.verify(a, old);
    try std.testing.expectEqual(8, try plan.layout.degree());
    const map = try plan.bitMap(a, old, 10_000);
    defer a.free(map);
    for (map) |index| try std.testing.expect(index < 512);
}
```

`path(i)` lists consecutive segments for one field in arc-major, then lane-major order. `bitMap` maps each new bit to its original bit. Every bit along one path has to agree. [PortFields](../verify/AtgCheck/PortFields.lean) proves that summing over consistent settings recovers the original contraction for any signed table. It also proves the composition rule for two such maps.

By default the two ties use one XOR coordinate per step. Pass `.graph = try (try atg.mesh.Shape.init(r,m)).graph()` to use the word graph instead. The number of ports must equal D. The output degree is a power of two and can be specified explicitly. Extra slots carry zero-width arcs to the next port. The degree can increase for small D.

For maximum route length $l$ per tie, congestion $c$ per side and output degree $d_0$, the computed squared-energy factor is

$$
d_0(1+4cl/D).
$$

[PortRoutes](../verify/AtgCheck/PortRoutes.lean) proves the finite Poincaré comparison for all pseudometrics from a load bound. [PortFields](../verify/AtgCheck/PortFields.lean) separately bounds the energy of concatenations and ties. `verify` rechecks all endpoints, offsets, coverage, balanced degrees and the actual energy inequality.

## Give the graph a symbolic size

```zig
test "query a single remote bit" {
    const s = try atg.mesh.Schedule.init(3, 3, 3);
    try std.testing.expectEqual(576, s.depth);
    try std.testing.expectEqual(4707, s.padding);
    const address = atg.mesh.Schedule.Address{
        .field = 4, .high = &.{.{ .index = 575, .value = 2 }},
        .low = &.{4706}, .bit = 3,
    };
    try std.testing.expectEqual(1, try s.maskBit(address, 4, 0, 1));
}
```

The inputs are the number of cube axes k, the gap exponent g and the degree exponent parameter r. The hypothesis is uniform over modular prices. At least one **squared** corner distance differs from its target by more than $2^{-g}$. A finite sample does not establish the hypothesis.

The graph uses $b=2r$ bits per symbol and $n=bm$ symbols per word. With $h=\lceil\log_2 b\rceil$ the implementation uses

$$
q=2k\,2^g,\quad j=4hq,\quad
L=11+16h+4(g+1+2k+j\lceil\log_2 k\rceil),\quad m=k^j 2^L.
$$

A route changes one of b consecutive fields per step. The number of vertices is $2^{bn}$. Directions change at most m symbols. Before padding, their count including the local direction is at most $2^{n+bm}$. Raising this upper bound to r gives the number of vertices. The packed graph deletes the local direction and repeats nonzero directions up to the next power of two. `Shape` also works directly with arrays of bits when the address fits in memory.

[Mesh](../verify/AtgCheck/Mesh.lean) proves these sufficient dimensions. With each allowed step of length at most one, the mean squared distance for **every translation** is at most nine. Some vertex has mean distance at most three. [GeometricCycle](../verify/AtgCheck/GeometricCycle.lean) uses this bound to construct a compression cycle, then invokes OpenAI’s iteration and task deployment results.

For a complete cycle `mesh.Cycle.init(k,g)` uses 14,000,000 shrink phases followed by one refresh. This is a sufficient count from Bernoulli’s inequality. The symbolic direction width is $40\cdot4^{14000000}$ bits per symbol. `Cycle.route` queries a single step with sparse indices. `Cycle.phase` reports the factor on the main potential term. The recurrence also contains additive costs. Size computations use checked `u128` exponents. The remaining packing scale is obtained existentially in Lean.

## Six-point estimate

`energy.six.evaluate` takes a symmetric rational table of squared distances in A, B, C, D, M, N order. It reports both energies and two margins. [SixPoint](../verify/AtgCheck/SixPoint.lean) proves (10.1) with $J=31/16$ for all CAT(0) spaces and wire distances of prices over fields embedded in the complex numbers. It also proves the stronger coefficient $9/25$ in place of $1/3$ on AB. Taking the point at $6/11$ on CD and a second point at $11/36$ of the way to that point suffices for the two CAT comparisons.

The word graph implements the alternative used in OpenAI’s proof. The [fixed-degree construction](poincare.md) proves the uniform squared-distance inequality required in Section 10. The [six-point compiler](shrink.md) packs the corresponding demand groups.

[Acceleration guarantees](acceleration.md) · [Documentation](README.md)
