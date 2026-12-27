# Compile one retained digit

Use `atg.controller.digit.Worker` when you have a finite graph and want to evaluate one binary setting for many source words. The [complete example](../examples/worker.zig) compares two rail bits with two source bits. Run it with `zig build worker`.

~~~text
results=1,0 kernel=tree live_pairs=1 steps=723 words=227
~~~

Both evaluations use the same instruction tables. The source changes at position 3 between runs. You can also [supply the graph as JSON](cli.md#run-one-retained-digit).

## Zig API

~~~zig
const ctl = atg.controller;
var worker = try ctl.digit.Worker.compile(a, model, .{ .old = 0, .shift = 0 }, .{});
defer worker.deinit();
const pair = ctl.side.Pair{ .selector = 0, .descriptor = 0 };
const bit = try worker.execute(a, pair, model.source, &.{ 0, 1 }, .{});
~~~

`model` is a `ctl.model.Model`. For $E$ rail axes, the graph has $2E$ rail output pins followed by `catalog.width` side pins. The side catalog assigns literals and source positions to each selector and descriptor pair. The compiler checks the model and uses its main graph. Pass an empty `settings` slice when you only want a digit.

The worker owns all allocated data after compilation. It borrows the current bit arrays only for the duration of `execute`. Use `worker.work()` to inspect RAM steps and words per execution. Set `limits.report.worker` during compilation to reject large programs and pass the same worker limits to `execute`.

## What the worker computes

1. The [report index](../src/feedback_report.zig) finds the pairs whose two signed shifts sum to `old`. An invalid pair index raises an error. A pair from a different exponent has a valid encoding but fails the first guard and contributes zero.
2. [Worker.compile](../src/feedback_digit.zig) contracts the graph with sparse signed arithmetic. It enumerates the relevant source bits, the rail coordinates and the matching pairs. The stored `source_positions` list shows exactly which input positions it considers. Compilation uses the source length independently of the supplied bit values.
3. For an integer graph entry $v$ and shift difference $k=\text{shift}-\text{old}$, the answer is zero for $k<0$. Otherwise it is $\lfloor v/2^k\rfloor\bmod 2$. Negative integers use sign extension. Sparse storage can skip an arbitrarily long gap between exponents within the integer type's range.
4. The worker compiles gates and checks the product on a [signed RAM](../src/feedback_factor.zig). A single table suffices if up to three observed pins determine the answer. Otherwise the compiler builds a decision tree with one checked private bit for each binary operation. A trace with an incorrect intermediate bit fails the corresponding local check.

`worker.index.matches` lists matching pairs in selector-major order. The report has $2r+1$ bits and $r+2$ guards, where $r$ is the bit length of the total number of pairs. Each guard reads up to three bits. The initial flag starts at one. For each count digit, the number of live words doubles and the digit supplies zero or one additional live word. The last guard excludes the idle word.

## Controlling cost

| Setting in `ctl.digit.Limits` | Default | What it controls |
|---|---:|---|
| `model.operations` | 10,000,000 | Graph contraction budget |
| `graph_entries` | 262,144 | Number of entries in the graph output |
| `truth_entries` | 262,144 | Matching pairs times $2^{2E+s}$, where $s$ counts distinct source positions read by those pairs |
| `report.pairs` | 1,048,576 | All selector and descriptor pairs |
| `report.observations` | 10,000,000 | Observation budget for the single-table search, and the maximum input length for direct tree compilation |
| `report.worker.steps`, `report.worker.words` | 10,000,000 each | RAM execution limits |

`ObservationLimit` stops an unfinished search. `UnreadableDigit` means that the complete single-table search failed for this encoding. The worker automatically uses the tree in the latter case. Call `ctl.reports.Circuit.compile` directly to choose the tree for an existing truth table. For $N>0$ truth entries the unoptimized tree uses at most $3(N-1)$ additional checks and private bits. Space can grow exponentially in the number of relevant input bits.

## Verification scope

[PlatformDigit](../verify/AtgCheck/PlatformDigit.lean) proves the shift cancellation and the borrow rule for signed binary digits. [PlatformScan](../verify/AtgCheck/PlatformScan.lean) and [PlatformReports](../verify/AtgCheck/PlatformReports.lean) prove the live word count and exact recognition of the exponent class. [Generated cases](../tools/report_cases.zig) replay concrete Zig gates, packets and intermediate bits in Lean.

The finite compiler assumes a worker can read all selected pins. Its RAM cost model differs from [the asymptotic board](platform.md#a-ram-board-at-every-large-scale). No uniform bound on the tree size or distributed placement follows from the finite example. The general first-pass correction and a joint installation remain open.

[Controller](feedback.md) · [Verification](../verify/README.md) · [Documentation](README.md)
