# Six-point reports across graph blocks

[`atg.shrink_reports`](../src/shrink_reports.zig) compiles one substep of Sections 10.2–10.7. It derives the rounded demand, the number of copies and the pinned bits for each pair of fields. Each nonzero pair selects one catalog by its rounded direction. An empty demand uses an empty list of counts. The compiler records both candidate energies before choosing one placement for **all** graph blocks.

## Compile a small example

A single bit enters a regular graph. Its rounded direction is either the AB or CD axis. The two catalogs below are identical. This example tests widths and accounting. A tensor substitution also needs [local maps and their identities](motif.md).

```zig
const std = @import("std");
const atg = @import("atg");
const reports = atg.shrink_reports;

test "record one occupied demand and two digit levels" {
    const a = std.testing.allocator;
    const n = try atg.slots.Shape.minimum(2);
    const zero = try a.alloc(usize, n);
    defer a.free(zero);
    @memset(zero, 0);
    const one = try a.dupe(usize, zero);
    defer a.free(one);
    one[0] = 1;

    var edges: [4]atg.energy.Arc = undefined;
    var topology: [4]atg.slots.Arc = undefined;
    for (&edges, &topology, 0..) |*e, *arc, i| {
        arc.* = .{ .from = i / 2, .to = (i / 2) ^ 1, .shift = i };
        e.* = .{ .from = arc.from, .to = arc.to, .shift = i,
            .widths = if (i == 0) one else zero };
    }
    const g = atg.energy.Layout{ .bases = 2, .lanes = n, .arcs = &edges };
    const catalog = atg.histogram.Catalog{
        .m = 2, .selector_bits = 2, .correction_bits = 0,
        .kinds = &.{.{ .class = .ordinary, .exponent = -7,
            .widths = &.{ 1, 0, 0, 0, 0, 0, 0, 0 } }},
    };
    const h = reports.Header{
        .graph = .{ .bases = 2, .lanes = n, .arcs = &topology },
        .menu = .{ .denominator = 1, .entries = &.{
            .{ .direction = .{ 0, 1 }, .catalog = catalog },
            .{ .direction = .{ 1, 0 }, .catalog = catalog },
        } },
        .bounds = .{ .m = 2, .j = try atg.Rational.init(63, 32),
            .c = atg.Rational.int(100) },
        .limits = .{ .fields = 4 * n, .high = 0, .low = 0,
            .population = 2, .levels = 4, .exponent = 16 },
        .exponent = 4,
    };

    var bare = try atg.shrink.Input.init(a, g, 4 * n);
    defer bare.deinit();
    const counts = try a.alloc([]const usize, bare.widths.len);
    defer a.free(counts);
    for (bare.widths, counts) |b, *out| {
        out.* = if (b[0] == 0 and b[1] == 0) &.{} else &.{1};
    }
    const levels = try a.alloc(usize, g.bases * (n / bare.packing.shape.K));
    defer a.free(levels);
    @memset(levels, 0);
    levels[0] = 1;
    levels[1] = 3;
    const settings = reports.Settings{ .counts = counts, .levels = levels };
    var step = try reports.Step.compile(a, h, g, settings);
    defer step.deinit();
    const public = try step.reports().issue(a, h);
    const checked = try step.reports().verify(a, h, g, settings);
    try std.testing.expectEqualDeep(public, checked);
    try std.testing.expectEqual(1, checked.exponent); // 4 - 7 + 1 + 3
    try std.testing.expectEqual(atg.slots.Choice.first, checked.placement);
    try step.wiring.verify(a);
}
```

## Use the reports

- `Header.block` optionally partitions the bases into graph blocks, numbered from zero with no gaps. An arc must stay inside a block. The menu is sorted lexicographically with distinct directions.
- `Settings.counts` follows the AB/CD occurrence order of [`shrink.Input`](shrink.md). `Settings.levels` is indexed by output base, then residual lane. The compiler checks the level range and its contribution to the exponent. The [digit expansion](planes.md) checks actual table entries.
- `Step.reports().issue` recomputes the block totals from base reports without access to private widths. `verify` additionally reconstructs those reports from the private graph, histograms and levels. Use `verify` when accepting reports from another party.
- `Step.substep` returns the weighted correction counts for the [halving checks](halving.md). `Step.wiring` stores parallel slots as runs. Both borrow storage from the step. Keep the input widths alive until `deinit`.

The global procedure checks the two weighted cutoffs separately. At an occurrence with high count $g$ and low count $l$ it adds $(g+l)^2$ to the error budget. For four successive supply widths the energy in units of $31/80$ is $10w_0^2+20w_1^2+6w_2^2+5w_3^2$. Placement one keeps the last four supplies. It wins a tie.

## Proofs and limits

[HistogramFields](../verify/AtgCheck/HistogramFields.lean) proves the selector encoding injective. [HistogramSix](../verify/AtgCheck/HistogramSix.lean) proves that the eight agreements on the six sites force one common ordering, counted once after both cutoffs. [HistogramSummary](../verify/AtgCheck/HistogramSummary.lean) checks the scalar and width formulas. [ShrinkGlobal](../verify/AtgCheck/ShrinkGlobal.lean) proves that summing integer costs over blocks chooses the cheaper placement in the real energy bound. The [generated example](../tools/shrink_cases.zig) checks a mixed selector against Lean.

[Six-point values](motif.md) constructs finite catalogs, enumerates histograms and compiles the actual local maps. Use a checked book’s `menu` for the width pass. [Graph substitution](factors.md) emits the corresponding ternary position trees. The cost bound still has to hold for the chosen catalog.

[Public load checks](load-reports.md) · [Bounded tasks](tasks.md) · [Documentation](README.md)
