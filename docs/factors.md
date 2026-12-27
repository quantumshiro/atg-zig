# Carry values through a six-point step

[`atg.factors`](../src/factors.zig) connects the [width and placement reports](shrink-reports.md) to the [six local maps](motif.md). Each output position contains a prepared [ternary contraction tree](tasks.md). After the six-point step, the nonempty fields retain the original slot numbers and source lanes. Empty parallel slots cost no space in the value graph.

## Start with a graph

To start from signed tables, [compile a replicated graph](factor-source.md) using `source.compile` or `source.fromProgram`.

Use [`fromLayout`](../src/factor_graph.zig) with an `energy.Layout` and a `tasks.grouped.Input`. For each position, order its arguments as follows.

1. Put the open bits first, in leg and then bit order.
2. Append the incident fields in arc order. An incoming field at lane $j$ uses the width at source lane $j\mathbin{\mathrm{xor}}\mathrm{shift}$.
3. Supply an index into a list of prepared recipes. Any number of sites may share a recipe.

The constructor deep-copies its input. Use `Graph.deinit` when done. For irregular open arguments, `graph.assemble` takes explicit logical pin numbers per position and borrows the input arrays. The example uses one open argument and allocates the address lists in a `graph.Store`.

## Recover both signs through a carry

The two endpoints of one old wire are the only nonconstant sites of the graph. Summing over that bit gives $+2$ or $-2$ according to the input. The unobserved AM bit contributes a factor of two inside each template. Each of the two identical numbered terms has weight $1/4$. Both produce a zero low digit. Eight choices of local levels per histogram give 16 terms. The initial power is $2^{-9}$.

```zig
const std = @import("std");
const atg = @import("atg");
const energy = atg.energy;
const motif = atg.motif;
const graph = atg.factors.graph;
const fuse = atg.factors.fusion;

test "a nonzero level and two selectors" {
    const a = std.testing.allocator;
    const n = try atg.slots.Shape.minimum(2);
    const w = try a.alloc(usize, n);
    defer a.free(w);
    @memset(w, 0);
    const empty = try a.dupe(usize, w);
    defer a.free(empty);
    w[0] = 1;
    var arcs: [4]energy.Arc = undefined;
    for (&arcs, 0..) |*arc, i| arc.* = .{ .from = i / 2, .to = (i / 2) ^ 1, .shift = i, .widths = if (i == 0) w else empty };
    const g = energy.Layout{ .bases = 2, .lanes = n, .arcs = &arcs };
    var cfg = fuse.Config{
        .bounds = .{ .m = 1, .j = try atg.Rational.init(63, 32), .c = atg.Rational.int(300) },
        .reports = .{ .fields = 1 << 18, .high = 32, .low = 32, .population = 64, .levels = 64, .exponent = 1000 },
    };
    cfg.exponent = -9;
    const truth = atg.task_truth;
    var unit = try truth.compile(a, 0, &.{1}, cfg.graph.lookup);
    defer unit.deinit();
    var start = try truth.compile(a, 2, &.{ 1, 1, -1, -1 }, cfg.graph.lookup);
    defer start.deinit();
    var end = try truth.compile(a, 1, &.{ 1, 1 }, cfg.graph.lookup);
    defer end.deinit();
    var store = try graph.Store.init(a);
    defer store.deinit();
    const sites = try store.mem().alloc(graph.Site, 2 * n);
    @memset(sites, .{ .open = &.{}, .recipe = 0 });
    sites[0] = .{ .open = &.{0}, .recipe = 1 };
    sites[n].recipe = 2;
    const before = try graph.assemble(store.mem(), 2, n, 2, sites, &.{ unit.prepared, start.prepared, end.prepared }, &.{.{ .arc = 0, .from = 0, .to = n, .width = 1 }}, cfg.graph);
    // The unobserved AM bit gives the product a factor two. Its low
    // digit is zero for every assignment. Both copies have weight 1/4.
    const eq: []const i8 = &.{ 1, 0, 0, 1 };
    const k = motif.Term{ .widths = .{ 0, 1, 1, 0, 0, 0, 0, 1 }, .exponent = -2, .maps = .{ .dense = .{ &.{ 1, 1 }, &.{1}, eq, eq, &.{ 1, 0, 0, 1, 1, 0, 0, 1 }, &.{1} } } };
    var b = try motif.Book.init(a, 1, 1, &.{.{ .direction = .{ 0, 1 }, .terms = &.{ k, k } }}, .{});
    defer b.deinit();
    var family = try atg.factors.generate(a, g, before, b, cfg, .{});
    defer family.deinit();
    var sum = try family.replay(a, before, &.{1}, 1 << 36);
    defer sum.deinit();
    try std.testing.expectEqual(16, family.terms.len);
    try std.testing.expectEqual(4, sum.surviving);
    try std.testing.expectEqual(-1, sum.full.signum());
    try std.testing.expectEqual(-8, sum.full.logFloor().?);

    var table = try atg.factors.terminal.fromFamily(a, family, true, .{});
    defer table.deinit();
    var cpus = try atg.factors.batch.compile(a, table, .{});
    defer cpus.deinit();
    try cpus.verify(a, table, .{});
    try std.testing.expectEqual(5, cpus.buckets.len);
    var output = try cpus.contract(a, &.{1}, 1 << 36);
    defer output.deinit();
    try std.testing.expect(try output.value.eql(a, sum.kept));
    try std.testing.expectEqual(sum.kept_surviving, output.paths);
}
```

For several steps, [compile a chain](chain.md) to two RAM programs and keep the discarded terms at their original powers.

## Choose one setting or enumerate all of them

| API | Contract |
|---|---|
| [`compile`](../src/factor_fusion.zig) | Takes one histogram per occurrence and one level per output position. Opens both ends of each old field. Sums the local supply edges, including selector choices. Reuses a unique selector without allocating a local variable. |
| `Stage.contract` | Returns the integer sum and the surviving path count at one setting. Its external power is `stage.step.decision.exponent`. The stage borrows the original layout. `takeGraph` consumes it and hands back the independent graph. |
| [`generate`](../src/factor_family.zig) | Enumerates the Cartesian product of count vectors. Compiles the wiring once per profile and takes every digit level from zero through the number of bound bits at each position. |
| `Family.replay` | Compares the complete sum with the original contraction at the requested open input. Reports the retained and discarded contributions and the surviving paths with multiplicity. |
| `Family.check` | Reissues one term using the original width reports, then compares the exponent, cutoffs, serialized nodes, open pin labels and occupied fields. |
| [`trace.issue`](../src/factor_trace.zig) | Reads actual child boundaries and bindings, checks the two occurrences of each active bit and reconstructs the fixed selectors. `push` inserts them. `pull` rejects inconsistent codes. |

The graph uses one private slot for each opened half-bit. The two ends of a local supply field use the same private slots. Retained fields use the public slots and preserve the parallel split from the cost model. The compiler recomputes squared energy on the occupied fields. Moving an old site also moves all its open arguments. `View.grouped` returns the inverse open-pin permutation when all positions at each base have the same number of complete groups.

Generation computes the full family to keep truncation observable. `Term.keep` records both correction cutoffs. Structural checks, the population and exponent limits and the per-tree budgets must hold for the full family. Exceeding a budget stops enumeration with an error. A small finite instance can use more message bits after substitution. For a saving, separately check the full [round bounds](halving.md).

Use [degree restoration and lane regrouping](factor-lift.md) to transfer the site tables and their shared cut packets between layouts.

## Compile the result to RAM

[`terminal.fromFamily`](../src/factor_tasks.zig) uses all retained settings when the third argument is `true`. Set it to `false` to include the discarded terms as well. Supply the original `groups` and common interval size `q` for a task block with several legs. By default every logical pin is its own group. For an arbitrary list of graphs and per-position worker numbers use `terminal.compile`. Both entry points read back every query, check that each group and its legs reach one worker, and build a shared trie from the actual postfix trees.

A contiguous range of lanes going to the same pair of workers uses the low bits of the original XOR shift. Very sparse ranges use one port per occupied field. The order of the message bits is unchanged. Every term exposes a `.block()` for the [exterior sum](task-sum.md). Keep the graphs alive while using the terminal and its blocks.

[`batch.compile`](../src/factor_batch.zig) sorts alternatives by exponent, then by original index. It emits an independent [RAM image](island-ram.md) for each exponent. The images can outlive the graphs. In the example there are five exponents from $-11$ to $-7$. On input 1 the processor at $-10$ returns $-4$ and the others return zero, so the reconstructed result is $-4\\cdot 2^{-10}=-1/256$. If every setting was discarded, one empty menu represents zero. `Batch.descriptors` gives one processor cell per exponent for a positive power-of-two number of elementary factors with equal pin counts. The stage interface uses signed 64-bit exponents.

## Lean coverage

[Whole-graph substitution](../verify/AtgCheck/FusionExpansion.lean) opens the demand wires, then inserts the balanced six-point identities. [Local aggregation](../verify/AtgCheck/FusionLocal.lean) uses the same sum and digit gates as the task dictionary. [Fixed selectors](../verify/AtgCheck/FusionFixed.lean) justifies group-specific omissions. [Wiring certificates](../verify/AtgCheck/FusionRouting.lean) suffice for weighted recovery on all assignments. They require the correspondence between each local child and its old factor, the two bit enumerations and the omitted-selector evidence. The [generated case](../tools/fusion_cases.zig) checks the concrete address permutation and both signed sums. A general proof of the Zig compiler producing those certificates for all inputs remains separate.

[TerminalKeys](../verify/AtgCheck/TerminalKeys.lean) bounds the shared dictionary by the sum of the assignment counts of distinct headers. [TerminalSlice](../verify/AtgCheck/TerminalSlice.lean) partitions the settings by signed exponent and proves exact support counts on the resulting RAM. [Readback.execute](../verify/AtgCheck/TerminalFusion.lean) connects these results to all digits and histograms of a six-point step. Its inputs include the old wiring certificate, the parsed local tables and the identification of their arguments. The generated example runs the five actual programs on both inputs and checks the weighted totals in Lean.
