# Sparse compaction and long sorts

Section 10 uses two operations with fixed wiring. Compaction sends a small active subset to distinct output ports. Sorting rearranges a list through calls to a shorter device. Both operations carry their original indices.

## Prepare a graph once

Given `n` inputs and `m` outputs, the permitted number of active inputs is at most `floor(m/2)`. [`compaction.prepare`](../src/compaction.zig) tries private outputs, cyclic rows or the general two-bank construction according to size. `compaction.search` takes explicit bank widths and an exposure threshold. It first tries balanced rows and then enumerates ordered incidence lists. Both functions keep the graph independent of the active subset.

```zig
const std = @import("std");
const atg = @import("atg");

test "ten possible inputs and four active inputs" {
    const a = std.testing.allocator;
    var advice = try atg.compaction.search(a, 10, 8, .{
        .front = 2,
        .main_degree = 2,
        .reserve_degree = 2,
        .threshold = 2,
    }, .{ .max_trials = 1, .max_subsets = 175 });
    defer advice.deinit();
    try advice.verify(a);

    const g = advice.owned.graph;
    const active = [_]bool{ true, true, true, true, false, false, false, false, false, false };
    var m = try g.solve(a, &active);
    defer m.deinit();
    try m.verify(a, g, &active);
    try std.testing.expectEqualSlices(?usize, &.{ 0, 1, 5, 6 }, m.output[0..4]);
}
```

For a threshold of two, the offline checker visits 10 singletons, 45 pairs and 120 triples. The first bank reaches enough outputs for every triple. Every nonempty subset of at most two rows in the reserve bank has a column containing exactly one incidence. These two checks cover all 386 permitted active masks. The Zig tests also run each mask individually.

An online scan takes the first free primary output for each row. Counts and XORs track the remaining rows incident to each reserve output. An output enters the queue when its count reaches one. Removing a row can expose another output or make a pending entry stale. Each reserve incidence is inserted and removed at most once. After graph inspection, the solver visits at most `active_count * (main_degree + 2 * reserve_degree)` incidences.

Graph search and universal validation can be expensive. `TrialLimit`, `SubsetLimit` and `EdgeLimit` are resource limits. `NoAdvice` applies to the shape and degree constraints of a search. The paper allows a precomputed graph. The linear time bound applies to matching on a fixed graph.

### Proof of Lemma 10.2

- [Counting](../verify/AtgCheck/CompactCount.lean), [estimates](../verify/AtgCheck/CompactEstimate.lean) and [advice](../verify/AtgCheck/CompactAdvice.lean) give two finite lists by counting the bad choices. Repeated edges are allowed.
- [Splitting](../verify/AtgCheck/CompactSplit.lean) caps the incoming degree while preserving neighborhood sizes. [Greedy matching](../verify/AtgCheck/CompactGreedy.lean) bounds the residual size. [Peeling](../verify/AtgCheck/CompactPeel.lean) matches those rows at exposed incidences.
- [TwoBanks](../verify/AtgCheck/TwoBanks.lean) combines the finite conditions for arbitrary positive degrees. [SparseMatching](../verify/AtgCheck/SparseMatching.lean) gives the graph for every positive size with `n ≤ C m`, including real `C`, and bounds the linear work estimate. The degree constants are sufficient and can be very large.

## Sort using fixed-size calls

```zig
test "sort a list of length nineteen using sixteen-record calls" {
    const Row = struct {
        key: usize,
        id: usize,
        fn less(x: @This(), y: @This()) bool {
            return x.key < y.key;
        }
    };
    var rows: [19]Row = undefined;
    for (&rows, 0..) |*r, i| r.* = .{ .key = (2*i + 1) % 5, .id = i };
    const stats = try atg.columnsort.sort(Row, std.testing.allocator, &rows, 16, Row.less);
    try std.testing.expectEqual(7, stats.calls);
    try std.testing.expectEqual(2, rows[0].id);
    try std.testing.expectEqual(7, rows[1].id);
}
```

[`columnsort.Plan.run`](../src/columnsort.zig) accepts a custom device with a fallible `sort(ids, ctx)` method. The method receives exactly `base` indices and can compare them with `ctx.before(i, j)`. The base must be a power of two at least 16. The list length must be at least the base. The plan pads to the next power of two and performs three full column passes, including a transpose and its inverse, followed by half-shifted windows. Padding sorts after every record. Original positions break ties.

### Proof of Lemma 10.3

[ColumnStable](../verify/AtgCheck/ColumnStable.lean) proves that the unpadded output has the stable permutation `Tuple.sort`. [ColumnCircuit](../verify/AtgCheck/ColumnCircuit.lean) proves the recursion and [ColumnCost](../verify/AtgCheck/ColumnCost.lean) bounds the calls and fixed permutations. For list length `L` and device length `N`, the total position count is at most

$$16 L (1 + \log_2 L / \log_2 N)^8.$$

When `L ≤ N^c` for natural `c`, the device calls use at most `4 c^8` layers and `8 L c^8` positions. These estimates count the circuit. A sequential Zig run also allocates scratch storage and validates the returned permutation.

[Lean cases](../tools/lean_cases.zig) export the concrete assignment and sort above. Lean checks the injection, edge membership, stable order and plan data. The negative suite changes the output port and sorted index to create duplicates. The general proofs concern mathematical algorithms. They leave the Zig implementation of array updates, allocation and machine arithmetic outside the formal model.
