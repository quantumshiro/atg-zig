# Packed permutations for delayed RAM

Section 13 sorts each access record by its address, phase and clock. The [processor](../src/tag_cpu.zig) emits initialization writes followed by four fixed slots per step. An unused slot has its inactive bit set. The [radix sorter](../src/tag_route_delayed.zig) can insert additional gaps between groups. The memory scan skips both kinds of padding while retaining the address and value of the last live access.

```zig
const std = @import("std");
const atg = @import("atg");

test "read the delayed circuit's own wire assignments" {
    const a = std.testing.allocator;
    const m = atg.ram.Machine{
        .bits = 5, .capacity = 1, .steps = 4, .input = &.{3},
        .code = &.{ .{ .op = .load }, .{ .op = .sign }, .{ .op = .accept } },
    };
    const guesses = [_]u128{0} ** 4;
    var run = (try m.execute(a, &guesses)).?;
    defer run.deinit();
    const tag = atg.routing.Tag{ .height = 6, .width = 64 };
    const layout = try atg.tag_cpu.delayedLayout(a, m, tag, 2);
    var d = try atg.tag_cpu.inspectDelayed(a, m, &guesses, run, tag, 2, .{
        .wires = 5_000_000, .gates = 2_000_000, .incidences = layout.incidences,
    });
    defer d.deinit();
    try std.testing.expectEqual(-1, try d.network.weight(a, d.network.path));
    var live: usize = 0;
    for (0..d.rows.len) |i| {
        const x = try d.record(i);
        if (!x.gap and !x.inactive) live += 1;
    }
    try std.testing.expectEqual(14, live);
    try std.testing.expectEqual(336, d.rows.len);
}
```

The seven initial writes and seven reads occupy 14 live rows. Nine inactive processor slots and 313 gaps make up the rest. All 80 permutation calls have 64 words. Each word has 64 input bits, 64 output bits and six address bits. The circuit therefore charges 686,080 incidences.

## Choose an interface

| Entry point | Result |
|---|---|
| `delayed_sort.Shape.layout` | [Compute sizes](../src/tag_route_plan.zig) for arbitrary key and payload widths. `layout.uniform()` checks the sufficient size hypotheses for the uniform call bound. Small finite layouts can fall outside those hypotheses. |
| `delayed_sort.Trace.issue` | Produce a stable trace with forward and reverse addresses. `check` compares each address and every real or missing slot. `sorted` removes gaps. |
| `delayed_circuit.compile` | Build the [trivalent sorting circuit](../src/tag_route_sort_net.zig) with open input and output. Every emitted row starts with its gap flag. |
| `tag_cpu.Shape.hardwareDelayed` | Generate hardware from the processor shape and packing parameters. Program and input words remain open pins. |
| `tag_cpu.compileDelayed` | Supply a program, guesses and execution trace to obtain a signed network and witness. `inspectDelayed` also retains the sorted wire indices for readback. |

For a fixed public shape the order of the gates and tag ports is independent of all values. The [ordinary sorter](tag-ram.md) remains available for Section 11.

## Lean checks

[Stable.forced](../verify/AtgCheck/TagRouteScan.lean) treats equal keys and the canonical dummy suffix. [Plan.hardware](../verify/AtgCheck/TagRouteSortCost.lean) bounds the per-pass slot cost by $14n$ under the size hypotheses. [Memory.checked](../verify/AtgCheck/TagRouteRam.lean) gives uniqueness for the deterministic memory model. [Gaps.history_iff](../verify/AtgCheck/TagRouteGaps.lean) proves the physical scan equivalent to chronological reads and zero dummy reads, given the sorted live subsequence. [The generated example](../tools/delayed_cases.zig) exports every physical row of the network above and checks that subsequence, the scan, the sign and the call counts. A general proof that the Zig compiler always emits the required rows remains open.
