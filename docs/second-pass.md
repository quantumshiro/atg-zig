# Generate a finite second pass

Start with the [four-pin example](../examples/json/self.json). Run the first command to check the size of the problem. The second command builds the board, runs the signed RAM and verifies the result by replay.

~~~sh
zig build cli -- plan examples/json/self.json
zig build cli -- self examples/json/self.json
~~~

The two equality gates accept a rail word exactly when it matches the first two bits of the source. A single three-pin gate cannot see all four bits. The compiler produces two settings. Each fixes the first bit and checks the three others. Exactly one setting contributes on a matching word. Both give zero on every other word.

| Observable | Value | Reason |
|---|---:|---|
| Candidate columns | 20 | The only old exponent is zero. The integral graph has no nonzero bits below it. |
| Cells visited | 320 | 16 graph entries for each candidate |
| Settings | 2 | One nonzero column split by the first bit |
| Selectors | 3 | Two settings plus identity |
| Receipts | 2 | One old pair for each setting |
| Assignments | 12 | Four rail words for each selector, with no internal witness bits |
| Peak active bits | 6 | The largest simultaneous message load |
| Channel capacity | 8 | The next power of two that covers the peak |
| Pins per factor | 16 | Twice the channel capacity in the default layout |

To test repeated pairs, change the selector list to `[0, 0]` and repeat both pin expressions in the same order. The two old selectors have different codes. The compiled settings stay the same, while the receipts increase to four and the assignments to twenty.

## Compare the three methods

Change `lowering` in [self.json](../examples/json/self.json) and run `plan` again. These counts describe this graph with the default worker configuration.

| Method | Settings | Gates | Pins per factor | Assignments for one execution |
|---|---:|---:|---:|---:|
| `cover` | 2 | 4 | 16 | 12 |
| `words` | 4 | 16 | 16 | 20 |
| `tree` | 1 | 24 | 256 | 34,359,738,372 |

For this example, the tree has the fewest settings and the largest number of internal witnesses. The plan sets `within_limits.assignments` to false. Running `self` returns `AssignmentLimit` before building the board. Both other methods pass. Use `cover` as a starting point.

## Use the Zig API

Run the [complete external client](../examples/client/controller.zig) with `(cd examples/client && zig build self -Doptimize=ReleaseSafe)`.

The public entry point is `atg.controller.auto.Plan`. Given an allocator `a` and an imported `atg` module, the following code generates the same example.

~~~zig
const Plan = atg.controller.auto.Plan;
const code = atg.controller.side.Label{
    .word = .{ .length = 0, .value = 0 },
    .exponent = 0,
};
var plan = try Plan.compileFor(a, .{
    .rails = 1,
    .catalog = .{
        .selectors = &.{code},
        .descriptors = &.{code},
        .width = 2,
        .pins = &.{ .{ .source = 0 }, .{ .source = 1 } },
    },
    .graph = .{
        .bits = 4,
        .pins = &.{ 0, 1, 2, 3 },
        .gates = &.{ .equal(0, 2), .equal(1, 3) },
    },
}, .{});
defer plan.deinit();
const estimate = try plan.estimate(a, .{});
try estimate.check(.{});
var run = try plan.checked(a, .{});
defer run.deinit();
~~~

- `compileFor` copies the graph and catalog. It assumes the default 256-bit source length. For a different length, use `Plan.compile` with an empty settings slice and a source slice of that length. Its contents do not affect compilation.
- `Plan.estimate` uses the worker schema and needs no controller image. It counts one execution including identity. `Plan.checked` compares those counts with the run, verifies the comparison and repeats execution. The second run incurs additional work.
- To evaluate the graph on another bit string, call `plan.evaluate` with the allocator, the new source and the model limits. Release the returned result with deinit(). Its reduced, high and low arrays satisfy $F-\widehat Z=G+L$ coordinate by coordinate. This check omits physical execution.
- `Plan.checked` uses a single factor, one rail per axis and unit message alignment. Setting `execution.workers.jobs.strict` requests the stronger finite inequalities. It reserves at least 64 times the peak in channel capacity and 16 times that capacity in pins. Large strict layouts can exceed the default pin budget.

## Limits and guarantees

For each distinct sum of old shifts, the compiler scans the retained interval $[-30E,20E)$ for $E$ axes. It extracts signed binary digits from the contracted graph, skips zero columns and shares identical tables. Repeated old pairs still count separately. A negative coefficient can have many high one bits. Check the [digit worker](report-worker.md) when only one bit is needed.

The default cover drops irrelevant bits. For $m$ relevant bits it uses $d=\max(0,m-3)$ prefix bits, at most $2^d$ settings and $d+1$ gates per setting. The optional tree mode trades settings for hidden variables. Each additional hidden bit doubles the worker assignments for that setting. The words mode emits one setting for each accepting word on the relevant bits. All three strategies can be exponential.

The compiler defaults to 4,096 candidates, 1,048,576 cells, 1,024 settings and 4,096 gates. The CLI checks 4,096 pins per factor, 1,000 receipts and one million assignments. The plan output lists these last three checks separately. The graph contraction, path counts, trace, RAM and error bounds still have to pass during evaluation or replay.

[PlatformCover.lean](../verify/AtgCheck/PlatformCover.lean) proves the size, disjointness, absolute bound and exact sum for visible predicates. Its complete case covers all Boolean functions on $d+3$ bits. [Generated Lean cases](../tools/report_cases.zig) replay both Zig settings for all 16 inputs of this example. The general theorem assumes that the selected pins determine the predicate. The Zig code that finds these pins has finite tests.

For the [Lean construction on the full source word](platform.md#a-common-board-for-boolean-functions-of-the-source), the graph must be a Boolean function of the source, independent of the rail coordinate after the tape sum. The finite Zig compiler also handles rail-dependent examples.

A successful run checks $Z=I+F$ for the controller image on this finite board. The [uniform construction](platform.md) also needs an initial compression, a correction with the prescribed bound, and a single budget at every large scale. The finite algorithm has no such speed guarantee.

[CLI guide](cli.md) · [Section 15](feedback.md) · [Documentation](README.md)
