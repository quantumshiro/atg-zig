# Preserve signed values across layout changes

A [value graph](factors.md) associates a ternary table with every position. Changing its layout also changes where the arguments of each table are read. The [lift compiler](../src/factor_lift.zig) moves the tables and builds local equality checks for every repeated segment. It accepts any positive segment width, splitting it into powers of two for the uniform leaves.

```zig
const std = @import("std");
const atg = @import("atg");
const f = atg.factors;

test "two signed copies through degree restoration" {
    const a = std.testing.allocator;
    const G = atg.program.Gate;
    var s = try f.source.fromProgram(a, .{
        .program = .{ .bits = 2, .pins = &.{0}, .gates = &.{ G.equal(0, 1), G.sign(1) } },
        .copies = 2, .interval = 1, .shifts = &.{ 0, 1 },
    }, .{ .padding = .{ .minimum = 2 } });
    defer s.deinit();
    var out = try f.lift.restoreDegree(a, s.layout, s.view, .{}, .{});
    defer out.deinit();
    var tasks = try f.terminal.compile(a, &.{.{ .view = out.view, .cuts = out.boundary }}, .{});
    defer tasks.deinit();
    var cpu = try tasks.program(a, 0, .{});
    defer cpu.deinit();
    const r = try cpu.contract(a, &.{ 1, 0 }, 1 << 26);
    try std.testing.expectEqual(-1, r.value);
    try std.testing.expectEqual(1, r.surviving);
}
```

## Keep shared arguments across stages

- `lift.restoreDegree` builds the restoration plan. `lift.regroup` selects the lane map, packs fields and cuts exceptional ones. To use an existing plan, pass a `lift.Route` to `lift.compile`. The output owns the new layout, recipes, positions and boundary.
- `output.destination[i]` is the new host of site $i$. `output.wiring.push` maps old active bits to new active bits followed by newly cut packets. `output.evaluate` also accepts true open bits and any previous cut packets.
- For a later lift pass `.{ .prior = output.boundary }` in the configuration. For a six-point step, call `boundary.through(arena, stage.step, limits)` and validate the result against the emitted view. The arena owns the returned packet data.
- Always pass the resulting boundary to `terminal.compile` as `.cuts`. Without it, the compiler interprets every argument as a genuine external pin. Keep the lifted graph alive while using the terminal.

A [boundary](../src/factor_boundary.zig) stores each shared field once. Both endpoints refer to the same bits. The receiver applies the inverse XOR shift. Zero-width fields still retain their two locations. Padding is charged in full and admits only zero. A worker assignment that splits a packet at either end is rejected with `SplitCut`.

The mixed example in the source tests has eight input bits. Six are cut, while the other two travel on paths containing six physical bits. The padded terminal charges 150 bits. Only 12 are free before checking the relay constraints. Exactly two assignments survive, both with sign $-1$.

## Proof boundary

[Equality leaves](../verify/AtgCheck/LiftEquality.lean) compare the two argument slices using the four literal entries of the Zig table. [Placement](../verify/AtgCheck/LiftPlacement.lean) specifies the old argument slices, child locations and which repeated segments each leaf reads. [Recovery and contraction](../verify/AtgCheck/LiftContraction.lean) prove uniqueness of the source for every nonzero path, equality of signed sums and equality of absolute sums under those conditions. The [generated case](../tools/lift_cases.zig) reads back a three-bit relay forest, compares every physical weight in Lean and checks the RAM totals, including cancellation. These general theorems assume the local placement certificate. The Zig builder itself still needs a universal source-level proof.
