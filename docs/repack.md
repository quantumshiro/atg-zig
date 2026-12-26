# Regrouping fields without changing a contraction

[`atg.repack`](../src/repack.zig) turns a [lane choice](lanes.md) into the loopless, regular layout in Section 10. It supplies an exact route for every old field, including width-zero fields. The result can be passed to `energy.Layout.loads`, `shrink.Input.init` or other layout consumers.

## Run a mixed example

The example has two exceptional bases. Their incident fields become shared arguments, with six bit positions reserved for each. The remaining two bits travel through splitting and joining trees.

```zig
const std = @import("std");
const atg = @import("atg");

test "reconstruct an assignment after regrouping" {
    const a = std.testing.allocator;
    const heavy = [_]usize{ 6, 0, 0, 0 };
    const zero = [_]usize{0} ** 4;
    const one = [_]usize{ 0, 1, 0, 0 };
    var edges: [8]atg.energy.Arc = undefined;
    for (&edges, 0..) |*edge, i| {
        const v = i % 4;
        edge.* = .{ .from = v, .to = (v + 1) % 4, .shift = i % 4, .widths = if (i == 0) &heavy else if (v == 2) &one else &zero };
    }
    const old = atg.energy.Layout{ .bases = 4, .lanes = 4, .arcs = &edges };
    const p = atg.lanes.Parameters{ .reference = 32, .high = 4, .d = 2, .r = 4, .tight = true };
    var x = try atg.lanes.choose(a, old, 0, p);
    defer x.deinit();
    const o = atg.repack.Options{ .cut_padding = 6 };
    var result = try atg.repack.compile(a, old, 0, p, x, o);
    defer result.deinit();
    const report = try atg.repack.verify(a, result, old, 0, p, x, o);
    try std.testing.expectEqual(6, report.active_bits);
    try std.testing.expectEqual(144, report.padded_width);
    var map = try atg.repack.wiring(a, result, old, 0, p, x, o, 150);
    defer map.deinit();
    const source = [_]u1{ 0, 1, 1, 0, 1, 1, 1, 0 };
    var routed: [150]u1 = undefined;
    var output: [8]u1 = undefined;
    try map.push(&source, &routed);
    try map.pull(&routed, &output);
    try std.testing.expectEqualSlices(u1, &source, &output);

    const tree = atg.tasks.tree;
    const limits = tree.Limits{ .key_bits = 128, .scratch_bits = 64, .operations = 256 };
    const book = [_][2]tree.Node{ firstSign(0), firstSign(2), firstSign(6) };
    var tables: [3]tree.Prepared = undefined;
    var n: usize = 0;
    defer for (tables[0..n]) |*t| t.deinit();
    for (&book, &tables) |*ns, *t| {
        t.* = try (tree.Tree{ .nodes = ns }).prepare(a, limits);
        n += 1;
    }
    const input = atg.tasks.grouped.Input{
        .legs = &.{ 0, 0, 0, 0 },
        .sites = &.{ 2, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1 },
        .recipes = &tables,
    };
    var g = try atg.tasks.grouped.compile(a, old, 0, p, x, o, result, input, .{
        .plan = .{
            .records = 4000, .open_bits = 0, .message_bits = 150,
            .task_ports = 128, .task_work = 2048, .block_work = 20000, .key_bits = 128,
        },
        .lookup = limits,
        .advice = .{ .rows = 256, .operations = 100000, .vertices = 10000 },
    });
    defer g.deinit();
    const short = try g.contract(a, &.{}, 1000000);
    const all = try g.plan.contract(a, g.dictionary, &.{}, 20000000);
    try std.testing.expectEqual(256, short.assignments);
    try std.testing.expectEqual(4096, all.assignments);
    try std.testing.expectEqual(256, all.surviving);
    try std.testing.expectEqual(short.value, all.value);
}

fn firstSign(n: usize) [2]atg.tasks.tree.Node {
    return .{
        .{ .inputs = 1, .body = .{ .leaf = .{ .legs = 1, .data = &.{ 1, -1 } } } },
        .{ .inputs = n, .body = .{ .join = .{ .children = if (n == 0)
            &.{.{ .root = 0, .fields = &.{.{ .source = .zero }} }}
        else
            &.{.{ .root = 0, .fields = &.{.{ .source = .argument }} }} } } },
    };
}
```

## Compile a route into tasks

The [task compiler](../src/task_grouped.zig) issues one message per nonempty active arc and one per high coset of each cut arc. The original recipes are indexed by base and lane. Within a recipe, open arguments come first in leg order, followed by incident fields in original arc order. Each open leg supplies `w` bits per old lane. An interval of `w * choice.transform.low` bits moves intact. Keep the prepared recipes alive until the grouped plan is released.

In the example each table returns the sign of its first bit, with an empty input contributing one. The source and destination signs cancel in pairs. The 150 message positions comprise 8 independent bits, 4 equality relays and 138 forced zeros. The direct [task evaluator](tasks.md) visits 4,096 assignments after setting the padding. Only 256 pass. The grouped evaluator visits just those 256 assignments. Both signs and counts agree.

[TaskRelay](../verify/AtgCheck/TaskRelay.lean) orients the actual relay edges toward the first occurrence of each source bit. Depth decreases strictly on the way to that occurrence. Local equality tests therefore enforce the global copy constraint. The [generated proof](../tools/repack_cases.zig) checks this orientation for all 150 positions and proves the sum identity for any integer-valued function on the eight original bits.

## Read a route

`Plan.path(arc * old.lanes + lane)` gives all segments in traversal order. A segment records the output arc, source lane and starting bit offset. Read the width from the original field. For a cut it returns an empty slice. `Plan.cut` gives both endpoints and the number of reserved bits for that same index.

For an active arc, each intersection of a source and destination group forms a bundle. Its size is the smaller grouping factor. Within each bundle the new source index fixes the order at both ends. The address of the opposite lane follows from the [translation rule](../verify/AtgCheck/Displace.lean). Each group has at most one incoming and one outgoing trunk. Trivalent auxiliary tables connect these trunks to the bundles. Each active arc has a zero-width reverse arc. Three-cycles and two-cycles fill any missing slots. The default output degree is the larger of four and the original degree.

The plan owns its layout, segment lists and cut descriptors. `wiring` constructs a separate map with a caller-specified bit limit. The first `map.active` entries of `map.origin` are routed wires. The remaining entries are shared arguments. `null` denotes forced-zero padding. Repeated non-null indices must agree and each original bit must occur. Use separate buffers for the inputs and outputs of `push` and `pull`.

## Bounds and verification

`verify` recomputes the old and new loads, walks every path and checks endpoints and contiguous bit ranges. It counts each cut field once, including a field joining two exceptional bases. The position count, maximum load, maximum base sum, second moment, width energy, cut count and positive-part tail are checked with integer arithmetic. Divide `scaled_tail` by $n^2$ to get the sum of squared excesses at threshold $2RX/n$.

For old degree $d$ and new degree $d'$, put $K=3(1+8d^2)$. [XorRegions](../verify/AtgCheck/XorRegions.lean) proves the intersection criterion and the bound $4d$ on leaves per incident arc. [GroupTrees](../verify/AtgCheck/GroupTrees.lean) counts the internal vertices and [Loopless](../verify/AtgCheck/Loopless.lean) checks both degree deficits. Each group has at most $K$ bases after padding. A possible common constant in (10.7) is

$$
C_0=2+32K+6K\left(4+\sqrt{8+64K}+\sqrt{d'(8+64K)}\right).
$$

[RepackBound](../verify/AtgCheck/RepackBound.lean) combines the stronger coordinate choice with the incidence, width and padding conditions checked in the finite layout. [BarEstimates](../verify/AtgCheck/BarEstimates.lean) also works with the original factors 4 and 8. [CutCount](../verify/AtgCheck/CutCount.lean) bounds the total length reserved in a round, including padding. [PaddedWires](../verify/AtgCheck/PaddedWires.lean) proves that summing over consistent assignments recovers any input contraction exactly, even after composing maps. The generated Zig example checks the actual map from 8 to 150 positions. The proof reduces the decoder and proves the identity for every integer-valued table.

These statements use mathematical arrays and finite sets. The finite implementation returns allocation, overflow, shape, field-count, path-length or bit-budget errors when a requested representation cannot be built.

[Lane selection](lanes.md) · [Traced loads](dose.md) · [Documentation](README.md)
