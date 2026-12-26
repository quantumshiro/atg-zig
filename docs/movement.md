# Interpolation between terminal placements

Section 7 moves the indices of a tensor and returns independent shared labels. Alternative placements may have different error terms. The movement must preserve divisibility and control amplification of the small error even on inputs outside the ideal support.

[Moves.lean](../verify/AtgCheck/Moves.lean) proves OpenAI’s `Copy.Tools`. This includes the interpolation estimate for every finite joint distribution, copying with possibly inconsistent readings and preservation of the two errors by integer kernels. The interpolation proof uses equally spaced cuts. The original interval bisection is available separately through `movement.Interval`.

## Evaluate a row

The example has a 16-letter block. The two alternative positions have probabilities one half each and are a unit distance apart. The three returned registers correspond to exterior degrees 15, 8 and 1. Two subsets specify the values at the ends of each register.

```zig
const std = @import("std");
const atg = @import("atg");
const Q = atg.Rational;
const grid = atg.movement.grid;

test "signed interpolation" {
    const a = std.testing.allocator;
    const half = try Q.init(1, 2);
    const choices = [_]grid.Choice{
        .{ .finish = &.{false}, .weight = half, .cost = Q.zero },
        .{ .finish = &.{true}, .weight = half, .cost = Q.zero },
    };
    var plan = try grid.Plan.init(a, try grid.Grid.init(2), &.{16}, &.{Q.one}, &choices, Q.one);
    defer plan.deinit();
    const first = [_]usize{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14 };
    const tags = [_]grid.Register{
        .{ .left = &first, .right = &first },
        .{ .left = &.{ 0, 2, 3, 4, 5, 6, 7, 8 }, .right = &.{ 0, 1, 2, 3, 4, 5, 6, 8 } },
        .{ .left = &.{1}, .right = &.{1} },
    };
    var row = try plan.row(a, &.{1}, &tags, 2);
    defer row.deinit();
    try std.testing.expectEqualSlices(usize, &.{7}, row.input);
    try std.testing.expectEqualSlices(i128, &.{ -1, 1 }, row.weights);
}
```

This row reads input letter 7. It subtracts the first preparation from the second. With values 5/8 and 1, the result is 3/8. Equal preparations give zero because the middle register disagrees. On the diagonal, summing the branches restores the original input. Use `row.apply(K, values)` to evaluate a row against one tensor of the specified dimensions per choice.

## Construction and costs

For $m^2$ bits in a block the cuts have slopes $-m^2,-m^2+2m,\ldots,m^2$. Each cut uses a signed pair of exterior maps. The [anticommutator identity](../verify/AtgCheck/Blades.lean) returns the diagonal. The [degree bound](../verify/AtgCheck/Degree.lean) controls the two possible intermediate dimensions. The [grid proof](../verify/AtgCheck/GateSweep.lean) uses the first upward step and the preceding downward step, when present, to bound the expected extra cost by $2m+2$ per unit distance. Branch selection uses $m+1$ bits per block.

- `Plan.init` borrows the dimensions and the joint choices. The last argument is the width used to price branch selection. The caller supplies the geometry and the input prices. `adjusted_upper` subtracts the value of the returned labels.
- The register array follows leg order, then the least significant block first, then increasing slope. `selector_bits` gives its length. Each set must be sorted with no repetitions. Coincident endpoints use equal sets.
- `Plan.pick` minimizes the cost at each branch with exact rational arithmetic. `Plan.row` groups branches with the same first upward step and cancels opposite signs. It returns `error.TermLimit` if the remaining combinations exceed the last argument. Zig tests compare this evaluation with direct enumeration and explicit matrices.
- `Schedule.choose` gives sufficient thresholds for the grid estimate using the number of legs, load rate, diameter, width and tolerance. For large $m$ it can report the scale symbolically. Explicit grids require $m^2$ smaller than the machine word size and $m\le7$. Subset lists and returned register values can be large. The public [Zig implementation](../src/interpolate.zig) evaluates individual rows.

[High precision](high-precision.md) · [Verification scope](verification.md) · [Documentation](README.md)
