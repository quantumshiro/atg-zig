# Bounded tasks in Section 10

[`atg.tasks`](../src/tasks.zig) issues task connections, ordered input fields and work limits before any input is read. Each position queries a precomputed ternary dictionary once. The contraction sums the products of the answers over the shared messages.

## Compile a replicated program

The program below copies an open bit onto a shared wire, then contributes $-1$ when that wire carries a one. With four replicas and a shift of three, the second gate reads the shared bits in the order $3,2,1,0$. Each interval consists of two consecutive replicas.

```zig
const std = @import("std");
const atg = @import("atg");
const r = atg.tasks.replicas;
const Gate = atg.program.Gate;

test "one shared bit per replica, two reads per bit" {
    const a = std.testing.allocator;
    const request = r.Request{
        .program = .{
            .bits = 2,
            .pins = &.{1},
            .gates = &.{ Gate.equal(1, 0), Gate.sign(0) },
        },
        .copies = 4,
        .interval = 2,
        .shifts = &.{ 3, 0 },
    };
    var c = try r.compile(a, request, .{
        .plan = .{
            .records = 256, .open_bits = 16, .message_bits = 16,
            .task_ports = 8, .task_work = 1024, .block_work = 2048,
            .key_bits = 256,
        },
        .lookup = .{ .key_bits = 256, .scratch_bits = 16, .operations = 256 },
        .advice = .{ .rows = 64, .vertices = 1024, .operations = 12000 },
    });
    defer c.deinit();
    try std.testing.expectEqual(4, c.plan.report.traffic);
    try std.testing.expectEqual(12, c.plan.report.reads);
    const y = try c.contract(a, &.{ 1, 0, 0, 0 }, 100000);
    try std.testing.expectEqual(16, y.assignments);
    try std.testing.expectEqual(1, y.surviving);
    try std.testing.expectEqual(-1, y.value);
}
```

The [compiler](../src/task_replicas.zig) assigns one task per base gate and keeps all open legs of an interval together. The high shift permutes intervals. The low shift permutes entries inside each leaf. Set `varying` for gate-major tables indexed separately by replica. In uniform mode, only one table is encoded for an entire leaf. Free ends use unary all-one tables. A scalar one handles the empty product.

`Compiled.contract` takes original pin-major bits. `Compiled.contractWide` computes the whole tensor in that order by variable elimination. Pass `true` to count nonzero assignments before cancellation. Both functions charge finite work budgets. Dense outputs and dictionary rows still require space exponential in their respective bit widths.

## Specify a contraction tree

[`atg.tasks.tree`](../src/task_tree.zig) represents each local computation by nodes in postfix order. A leaf takes the product over replicas. A join routes ordered slices into its children, sums over local bound bits, then takes a [common ternary level](planes.md). Reusing a bound bit ties child arguments.

In this example two local terms are added. The unscaled sums for the two inputs are $-2$ and $1$. Their signed level-one digits are $-1$ and $0$.

```zig
test "sum a tied selector at the site" {
    const tree = atg.tasks.tree;
    const a = std.testing.allocator;
    const nodes = [_]tree.Node{
        try tree.Tree.fromLeaf(.{ .legs = 2, .data = &.{ -1, -1, 1, 0 } }),
        try tree.Tree.fromLeaf(.{ .legs = 1, .data = &.{ 1, 1 } }),
        .{ .inputs = 1, .body = .{ .join = .{
            .summed = 1, .level = 1,
            .children = &.{
                .{ .root = 0, .fields = &.{ .{ .source = .argument }, .{ .source = .bound } } },
                .{ .root = 1, .fields = &.{.{ .source = .bound }} },
            },
        } } },
    };
    var p = try (tree.Tree{ .nodes = &nodes }).prepare(a, .{
        .key_bits = 256, .scratch_bits = 8, .operations = 128,
    });
    defer p.deinit();
    var d = try tree.Dictionary.compile(a, &.{p}, .{
        .rows = 2, .vertices = 512, .operations = 512,
    });
    defer d.deinit();
    try std.testing.expectEqual(-1, try d.query(p, &.{0}));
    try std.testing.expectEqual(0, try d.query(p, &.{1}));
}
```

`Prepared` borrows the full immutable tree. `evaluate` computes one answer directly with a stack bounded by the node count. `Dictionary.compile` tabulates every assignment to every supplied recipe. It merges repeated keys. Raw `lookup` returns zero for unknown or malformed strings. A missing recipe during a structured `query` is an error. The separate preparation and advice budgets protect the host during construction.

## Compile a dense ternary table

Use [`atg.task_truth.compile`](../src/task_truth.zig) to turn a table of $2^n$ entries into a prepared dictionary recipe. Row order is most significant bit first. The recipe owns all its data.

```zig
test "a signed lookup on five inputs" {
    var data: [32]i8 = @splat(1);
    data[7] = 0;
    data[19] = -1;
    const a = std.testing.allocator;
    var row = try atg.task_truth.compile(a, 5, &data, .{
        .key_bits = 8192, .scratch_bits = 256, .operations = 10000,
    });
    defer row.deinit();
    try std.testing.expectEqual(-1,
        try row.prepared.evaluate(a, &.{ 1, 0, 0, 1, 1 }));
}
```

Up to four arguments fit a single leaf. Larger tables use two guarded branches per split. Each guard admits exactly one value of its private bit. The inactive branch returns one and the active branch reads the remaining address. The tree size is linear in the number of rows. Enumerating the local sums can cost quadratically many operations in that row count. The key, scratch and operation budgets still apply.

`Builder` lets a caller combine these tables with earlier prepared subtrees in one arena. `append` copies the rows and renumbers child references. Call `finish` and then `Tree.prepare` before use.

## Custom layouts

1. Give each `Open` base a list of owners, one per interval on all its legs. Pin order is base, leg, interval, bit.
2. Specify each `Message` in source lane order. An incoming field at lane $j$ uses the width at $j\mathbin{\mathrm{xor}}\mathrm{shift}$. Optional per-field padding is forced to zero. Both ports are charged even on a self-loop.
3. Supply a recipe index and ordered bindings for every position. Each open bit and each end of each payload bit must appear exactly once. `Plan.issue` validates the order, widths, ownership and coverage. It borrows prepared recipes and owns the compiled address maps.
4. Compare public claims using `Plan.check`. Call `evaluate` with actual open and shared strings. Pass a trace buffer to capture one answer per position. `verify` checks the entire trace, including signs. `contract` sums over payload assignments and inserts the unique zero padding.

The work model charges the actual input bits, ports, open intervals, field spans, one marker and answer per lookup, one step per key bit and one halt per task. `Report.traffic` counts messages once, with padding. `Report.reads` counts open bits plus twice the traffic. `contractWide` charges query table construction and scalar operations in the elimination plan. The work units describe the two algorithms. Host allocation, multiprecision limb costs and elapsed time are separate.

## Lean coverage

| Property | Proof |
|---|---|
| Prefix-free headers, lengths and malformed keys | [TaskKey](../verify/AtgCheck/TaskKey.lean) |
| Trie execution and postfix interpretation | [TaskTrie](../verify/AtgCheck/TaskTrie.lean), [TaskTree](../verify/AtgCheck/TaskTree.lean) |
| Dense tables of any arity, guarded splits and query correctness | [TaskTruth](../verify/AtgCheck/TaskTruth.lean), [serialized example](../tools/task_truth_cases.zig) |
| Local sums, sign and exact recovery | [TaskTable](../verify/AtgCheck/TaskTable.lean) |
| Endpoint counts and XOR-translated widths | [TaskPorts](../verify/AtgCheck/TaskPorts.lean) |
| Unique trace and task grouping | [TaskAgreement](../verify/AtgCheck/TaskAgreement.lean) |
| Padded and unpadded signed sums and path counts | [TaskPadding](../verify/AtgCheck/TaskPadding.lean) |
| Public and local report order, assuming deterministic reports | [TaskReports](../verify/AtgCheck/TaskReports.lean) |
| High and low shifts for arbitrary replica tables | [TaskReplicas](../verify/AtgCheck/TaskReplicas.lean) |

The general proofs take a well-formed port bijection and coverage by the dictionary as hypotheses. The Zig issuer checks the finite layout. [Tree cases](../tools/task_tree_cases.zig) and [replica cases](../tools/tasks_cases.zig) independently check both examples in Lean. Compiling the original gate network preserves its internal bit count. Reducing that count also requires [successful substitutions and repacking](halving.md).
