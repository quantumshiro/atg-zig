# Compiling task plans to a tagged processor

Section 11 groups graph blocks into cells. Each block has a finite list of settings. With the open pins fixed, choosing one setting and one message assignment per block gives a signed path. The library compiles the whole cell into a single program. It can execute one path, contract a small cell, or check a path against a fixed tagged circuit.

For a block $j$ let $S_j$ be its settings, $M_{js}$ its active message bits and $v_{js}(x,m)$ the product of the query table entries. The cell computes

$$
V(x) = \prod_j\left(\sum_{s\in S_j}\sum_{m\in\{0,1\}^{M_{js}}}v_{js}(x,m)\right).
$$

Replacing each $v$ by $|v|$ counts surviving paths. Equal settings remain distinct choices. Two opposite signs can cancel while both still contribute to the count. An empty menu gives zero and the empty product gives one.

## Run a five-bit example

Fix the processor before choosing the recipe. The single open bit selects either $+1$ or $-1$ from a one-leg table. The example checks both the RAM contraction and an actual assignment of the trivalent tagged circuit.

```zig
const std = @import("std");
const atg = @import("atg");
const R = atg.island_ram;
const T = atg.tasks;

test "one open input on fixed tagged hardware" {
    const a = std.testing.allocator;
    const layout = R.Layout{
        .pins = 1,
        .shape = .{ .bits = 5, .code = 9, .data = 4, .capacity = 5, .steps = 8 },
    };
    var h = try layout.hardware(a, .{ .height = 6, .width = 7 }, .{
        .gates = 1_000_000, .wires = 2_000_000, .incidences = 500_000,
    });
    defer h.deinit();

    const tree = T.tree.Tree{ .nodes = &.{.{
        .inputs = 1,
        .body = .{ .leaf = .{ .legs = 1, .data = &.{ 1, -1 } } },
    }} };
    var keys = [_]T.tree.Prepared{try tree.prepare(a, .{
        .key_bits = 1024, .scratch_bits = 64, .operations = 1000,
    })};
    defer keys[0].deinit();
    var d = try T.tree.Dictionary.compile(a, &keys, .{
        .rows = 2, .operations = 65536, .vertices = 65536,
    });
    defer d.deinit();
    const address = T.Binding{ .port = .{
        .open = .{ .base = 0, .leg = 0, .group = 0 },
    } };
    const graph = T.Layout{
        .tasks = 1, .q = 1, .messages = &.{},
        .bases = &.{.{ .legs = 1, .owners = &.{0} }},
        .positions = &.{.{ .task = 0, .recipe = 0, .fields = &.{address} }},
    };
    var task = try T.Plan.issue(a, graph, &keys, .{
        .records = 64, .open_bits = 1, .message_bits = 0,
        .task_ports = 1, .task_work = 65536,
        .block_work = 65536, .key_bits = 1024,
    });
    defer task.deinit();

    const blocks = [_]R.Block{.{ .settings = &.{.{ .plan = task }} }};
    const limits = R.Limits{ .bits = 5 };
    var p = try R.Program.compile(a, &blocks, d, limits);
    defer p.deinit();
    try p.verify(a, &blocks, d, limits);
    const total = try p.contract(a, &.{1}, 8);
    try std.testing.expectEqual(-1, total.value);
    try std.testing.expectEqual(1, total.surviving);

    const choices = [_]R.Choice{.{ .setting = 0 }};
    var path = (try h.prove(a, p, &.{1}, &choices)).?;
    defer path.deinit();
    try std.testing.expectEqual(-1, try path.check(a, h, p, &.{1}, &choices));
    try std.testing.expectEqual(0, try h.score(a, p, &.{0}, path.path));
}
```

## Supply a cell

| Type or operation | Contract |
|---|---|
| `Setting.plan` | Borrow a `tasks.Plan` that already contains all query addresses and the two endpoints of each active message bit. |
| `Setting.external` | Map each logical pin to a physical open offset. The default fills unused offsets in increasing order. |
| `Setting.fixed` | Assign physical offsets to constant bits. These offsets no longer consume logical pins. Every physical offset has exactly one source. |
| `Block.settings` | All alternatives must have the same logical pin count. An empty menu needs an explicit `Block.pins`. |
| `Program.compile` | Check each plan and project the shared dictionary. The returned arena owns the entire image, so the plans and dictionary may then be released. |
| `Program.verify` | Recompile from the original plans and compare code, data, schedules, statistics and bounds. This requires the original inputs to remain live. |
| `Program.run` | Supply the concatenated open pins and one `Choice` per block. Each choice includes physical message padding. A rejected path has `trace == null` and sign zero. |
| `Program.decode` | Recover the setting labels and messages from a canonical guess tape. A decoded path can still be rejected by a zero table entry. |
| `Program.contract` | Enumerate all canonical choices at one exterior input. Return `value`, `assignments`, `surviving` and `work`. |

The compiler packs exterior bits high end first across block boundaries. It groups adjacent reads within a single word into a shift and mask, then joins the fragments with OR. Fixed bits are folded into the base address. One indirect load reads a signed row from the projected trie. A zero row rejects. The low bit of a nonzero row controls the sign.

A selector word is needed only for menus with two or more settings. One guess supplies each packed message word. The receiving and sending queries both read that word, including on a self-loop. Masks force every unused bit to zero. A branch cannot add another witness by changing any padding or unused guess slot. Consecutive blocks reuse scratch because every read of a message or partial address follows its defining store.

## Reuse one circuit

1. Choose `Layout` explicitly or take `Descriptor.common(rows)`. Each cell must expose the same number of pins and use the same word width. The common layout takes the maximum code, input, capacity and step counts separately.
2. Call `layout.hardware` to build the fixed net. `Hardware.settings` contains the program, advice and padding. Only the open pins remain exterior wires.
3. Give each `Descriptor` a program per cell, an elementary-factor permutation, a dyadic exponent and an optional sign. `Stage.bind` takes ownership of the hardware on success. `Stage.compile` performs both steps. The number of cells and the number of whole factors per cell must be positive powers of two.
4. `Stage.entry` computes the exact weighted sum with `wide.Sum` and the unweighted surviving count. `Stage.prove` and `Trace.check` bind the individual RAM computations and circuit assignments to a particular row, input and set of choices. A different path with the same sign fails the check.

Release owned programs, paths, entries, proofs and stages with `deinit`. A bound stage owns the circuit and descriptor bits. Keep the program rows available when evaluating or proving entries.

## Resource limits

The executable accepts word widths from 5 through 128. With code length $c$, data capacity $d$, and public step count $t$, the fit checks require $2c+d \le 2^b$ and $4t \le 2^b$. `Limits` also caps allocation, settings, message volume, reads, table words and queries. Each distinct recipe header needs a dense table of $2^a$ words for arity $a$. This can exhaust the budget well before the word-width limit.

There is no single-integer rank for the exterior pins or for an individual message assignment. Exhaustive contraction uses a bounded `u128` mixed-radix counter and an `i128` cell value. It charges the full public time per assignment and fails when the requested enumeration cannot fit. The stage combines cell values and multiplicities with sparse exact arithmetic.

The direct compiler is a finite construction. Its dictionary expansion and sequential work do not establish the large-word running time from the packet argument of §11.

## What Lean proves

[AtgCheck.IslandRam](../verify/AtgCheck/IslandRam.lean) collects the proof. All names below are under that namespace.

| Result | Scope |
|---|---|
| `Collection.uniform` | A fixed relative program works for every pin assignment. The signed sum and absolute sum agree with the independent graph menus. |
| `Assembly.correct` | Absolute program counters, two-word opcodes, the terminal rejection guard and indirect reads implement the relative semantics. |
| `Bus.value` | Initial writes, four one-port memory cycles per instruction and final idle rows reproduce the assembled execution. |
| `Shape.Fits.checked` | Every guess tape has exactly one valid local tagged memory witness. Invalid witnesses contribute zero. |
| `Batch.Fits.evaluate` | The same finite processor shape, code length and data length work for all cells and pin assignments. |
| `Cells.Assignment.equivalent` | The weighted sum and support count agree with the grouped packet stage. |
| `complete`, `initial`, `launch` | The checked stage realizes the task panel. A supplied §10 reduction gives the initial comparison for §14. Later descent steps are explicit hypotheses. |

The proof uses natural-number addresses, arbitrary mathematical word widths, a finite state alphabet, one-bit fragments and a rectangular table layout. Zig shares identical tables, coalesces runs and checks host capacities. [Generated cases](../tools/island_ram_cases.zig) replay actual Zig opcodes, initial words, guesses, pointer values, accepted and rejected paths in Lean. They cover representative optimized executions. A source-level refinement proof of the Zig compiler and the concrete gate net remains separate.
