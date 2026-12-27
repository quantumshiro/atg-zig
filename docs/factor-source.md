# From replicated gates to a value graph

[`atg.factors.source`](../src/factor_source.zig) starts Section 10 with a sign table at every vertex. Use `fromProgram` with a [trivalent program](../src/program.zig) or `compile` with vertices of up to four legs. Both produce a regular layout and a tree for each position. They use the same pin order as the input, even when the graph compiler rearranges the local arguments.

## A self-loop and a free wire

The gate reads one open bit and then reads the same internal variable twice. The second occurrence is shifted by one replica. Its two values must coincide, and the sign is negative exactly when the open bit is one. A second internal variable has no incident gate.

```zig
const std = @import("std");
const atg = @import("atg");
const f = atg.factors;

test "two consistent loop values and four free assignments" {
    const a = std.testing.allocator;
    const program = atg.program.Program{
        .bits = 3,
        .pins = &.{1},
        .gates = &.{try atg.program.Gate.init(
            &.{ 1, 0, 0 }, &.{ 1, 0, 0, 1, -1, 0, 0, -1 },
        )},
    };
    var s = try f.source.fromProgram(a, .{
        .program = program, .copies = 2, .interval = 2,
        .shifts = &.{ 1, 0, 0 },
    }, .{});
    defer s.deinit();
    try std.testing.expectEqual(1, s.loops);
    try std.testing.expectEqualSlices(usize, &.{ 0, 2 }, s.internal);
    const open = [_]u1{ 0, 1 };
    try std.testing.expectEqual(-1,
        try s.evaluate(a, &open, &.{ 1, 1, 0, 1 }));

    var bank = try f.terminal.compile(a, &.{.{ .view = s.view }}, .{ .q = 2 });
    defer bank.deinit();
    var machines = try f.batch.compile(a, bank, .{});
    defer machines.deinit();
    var r = try machines.contract(a, &open, 1 << 20);
    defer r.deinit();
    try std.testing.expectEqual(8, r.paths);
    try std.testing.expectEqual(-1, r.value.signum());
    try std.testing.expectEqual(3, r.value.logFloor().?);
}
```

The processor enumerates 64 physical assignments. Its equality table admits only the 16 consistent copies, and the original gate accepts eight of those. The signed answer is $-8$.

## Input convention

- The fields `copies` and `w` are powers of two. The trivalent adapter takes `interval` as $w$. A position contains $w$ consecutive replicas. A displacement $s$ gives a shift of $\lfloor s/w\rfloor$ on the field and $s\bmod w$ inside the receiving leaf.
- In `Vertex` supply a row of $2^k$ ternary values for $k$ legs. Set `uniform = false` and concatenate one row per replica for varying tables. The trivalent adapter also accepts `varying` in gate-major order. The high bit of the table index is the first leg.
- Each internal index can occur at most twice. A pin can occur once. Missing ends receive an all-ones table. A nonzero shift requires both ends of an internal variable. A self-loop acquires an equality vertex. The empty product uses scalar ones.
- `Source.evaluate` takes the open bits in pin order and the internal bits in increasing variable order. In both lists the replica varies fastest. `Source.wiring.push` and `pull` map to the physical edge bits and back. An inconsistent copy fails before decoding. `Source.view.contract` sums over the entire physical graph.
- Use `s.layout` and `s.view` as inputs to [six-point substitution](factors.md). Its lane count must satisfy `slots.Shape.minimum`. Small instances can also go directly to [terminal tasks and RAM](factors.md#compile-the-result-to-ram), as in this example.

## Empty arcs and regularity

[`pad.complete`](../src/factor_pad.zig) keeps every occupied arc. Write $a_i,b_i$ for the deficits in outgoing and incoming degree and $R$ for their common total. A loop-free completion exists exactly when $a_i+b_i\le R$ at every vertex. List the deficits in vertex order on both sides. Rotate the incoming slots by the largest positive difference between the end of an incoming interval and the start of the corresponding outgoing interval, using zero if there is no positive difference. This matches all remaining slots in linear time after counting. Degree four suffices for a graph of valence at most four. For custom layouts the code can find the least admissible power of two above a specified minimum.

`pad.regularize` converts a sparse graph with many unused slots into another regular layout. It borrows the old recipes and pins, preserves the order of occupied arcs and exports the original slot numbers. The operation can change $d$, so the next step must use the new slot requirements. With the same positions and nonempty widths, the reported energies obey $d_{\rm old} Y_{\rm new}^2=d_{\rm new}Y_{\rm old}^2$. This is a finite option. The paper's degree restoration uses actual relay paths and a separate energy estimate.

## Proofs

[RegularCompletion](../verify/AtgCheck/RegularCompletion.lean) proves the feasibility criterion and [RegularValence](../verify/AtgCheck/RegularValence.lean) proves the degree-four bound. [SourceLeaf](../verify/AtgCheck/SourceLeaf.lean) connects the bit order to the actual dictionary language. [SourceRelay](../verify/AtgCheck/SourceRelay.lean) proves the signed and unsigned identities assuming the local incidence map and the rooted copy forest. The [generated test](../tools/source_cases.zig) checks the low-bit leaf encoding, forest, sign, number of paths and a tight rotation in the Lean kernel.
