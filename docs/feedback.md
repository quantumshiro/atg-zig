# Recovering the identity on the original rails

Section 15 applies one controller to two circuits on the same pins. On the original network it gives $Z$. On a smaller stage it gives $\widehat Z$. A second compression, followed by trimming, gives $F$. The controller then reads its own program. The exact equality $Z=I+F$ yields

$$
I=(Z-\widehat Z)+(\widehat Z-F).
$$

The contradiction in the paper requires **both** this identity and a strict spectral saving with the prescribed errors. A finite example can demonstrate the identity alone.

To start with a graph and generate all the retained settings, see the [finite second pass](second-pass.md). It includes a resource estimate and a full replay.

For a standalone graph with a known old exponent, [compile one retained digit](report-worker.md). The example uses the same checks for multiple source words.

## Run one rail

The example uses two old selectors and one accelerator descriptor. One side pin is fixed to zero. The other reads from the actual program image. The compressed branch checks equality of the rail ends and requires the side pin to be one.

```zig
const std = @import("std");
const atg = @import("atg");
const C = atg.controller;

test "self execution and independent active-word replay" {
    const a = std.testing.allocator;
    const source = try C.sourceBits(a, C.image(), 5, 256);
    defer a.free(source);
    const selectors = [_]C.side.Label{
        .{ .word = .{ .length = 1, .value = 0 }, .exponent = 0 },
        .{ .word = .{ .length = 1, .value = 1 }, .exponent = 0 },
    };
    const catalog = C.side.Catalog{
        .selectors = &selectors,
        .descriptors = &.{.{ .word = .{ .length = 0, .value = 0 }, .exponent = 0 }},
        .width = 1,
        .pins = &.{ .{ .literal = 0 }, .{ .source = 0 } },
    };
    const graph = atg.program.Program{
        .bits = 3,
        .pins = &.{ 0, 1, 2 },
        .gates = &.{ .equal(0, 1), .pin(2, 1) },
    };
    const m = C.model.Model{
        .rails = 1,
        .catalog = catalog,
        .source = source,
        .graph = graph,
        .settings = &.{.{ .key = .{ .old = 0 }, .exponent = 0, .task = graph }},
    };
    const layout = C.jobs.Layout{
        .axes = 1,
        .p = 1,
        .intervals = 1,
        .channels = .{ .factors = 1, .quantum = 1, .lambda = 8, .per_factor = 16 },
    };
    var h = try C.jobs.Hardware.init(a, layout, .{});
    defer h.deinit();
    var r = try C.execution.self(a, h, m, .{});
    defer r.deinit();
    try r.verify(a, h, m, .{});
    try std.testing.expectEqual(2, r.stats.receipts);
    var obs = try C.capture.observe(a, h, m, r, .{});
    defer obs.deinit();
    try obs.verify(a, h, m, r, .{});
    try std.testing.expectEqual(16, obs.branches[1].slice.len);
    try std.testing.expectEqual(132, obs.visits);
    const value = try obs.z[0].toDyadic();
    try std.testing.expectEqual(2, value.m << @intCast(value.exp));
}
```

Here $F=(1,0,0,1)$ and $Z=(2,0,0,2)$. [`execution.self`](../src/feedback_execution.zig) runs the actual controller image and sums hidden assignments. [`capture.observe`](../src/feedback_capture.zig) enumerates every active word, including rejected words. There are four identity entries and $2\cdot16\cdot4$ visits for the two receipts. `obs.original` contains $4+16\cdot4$ entries because each slice sums the receipts. For a different padded source, call `execution.run` and supply that source in `m`.

## Build and inspect a controller

| Step | Zig entry points under `atg.controller` | Lean result under `AtgCheck.Feedback` |
|---|---|---|
| Choose symbolic sizes at $h=2^n$ | [`scale.Budget.init` and `Depth.init`](../src/feedback_budget.zig) | [`Budget.fits`](../verify/AtgCheck/FeedbackFits.lean), [`Budget.admits`](../verify/AtgCheck/FeedbackCompressor.lean) |
| Route each axis to its required pin intervals | [`concentrator.Network`](../src/feedback_concentrator.zig), [`router.Hardware.configure`](../src/feedback_router.zig) | [Existence of matchings](../verify/AtgCheck/FeedbackMatchingAdvice.lean), [dispatch](../verify/AtgCheck/FeedbackDispatch.lean) |
| Balance simultaneous task loads and restore the rail totals | [`balance.allocate`](../src/feedback_balance.zig), [`jobs.Hardware.assign`](../src/feedback_jobs.zig) | [`Balance.joint`](../verify/AtgCheck/FeedbackBalance.lean), [`Budget.allocate`](../verify/AtgCheck/FeedbackAllocate.lean) |
| Pack directed messages, including self messages, and send both copies | [`packing.Packing`](../src/feedback_packing.zig), [`transport`](../src/feedback_transport.zig) | [`Pack.bijection`](../verify/AtgCheck/FeedbackPack.lean), [padding bounds](../verify/AtgCheck/FeedbackPadding.lean) |
| Check one signed RAM trace tile by tile | [`trace.Trace.issue` and `local`](../src/feedback_trace.zig), [`tiles.Grid`](../src/feedback_tiles.zig) | [`RAM.unique`](../verify/AtgCheck/FeedbackRAM.lean), [tile exchanges](../verify/AtgCheck/FeedbackTiled.lean) |
| Generate old pairs and check worker products | [`side.Template`](../src/feedback_side.zig), [`schema.Schema`](../src/feedback_schema.zig), [`factor.execute`](../src/feedback_factor.zig), [`workers.Plan.compile`](../src/feedback_workers.zig) | [`Side.exact`](../verify/AtgCheck/FeedbackSide.lean), [`Cluster.run`](../verify/AtgCheck/FeedbackCluster.lean) |
| Compare and trim the second compression | [`model.evaluate`](../src/feedback_plan.zig) | [`Main.full`](../verify/AtgCheck/FeedbackMap.lean), [`Plan.compressed`](../verify/AtgCheck/FeedbackPlan.lean) |
| Apply the controller to its own code | [`execution.self`](../src/feedback_execution.zig), [`capture.observe`](../src/feedback_capture.zig) | [`Loaded.exact`](../verify/AtgCheck/FeedbackLoaded.lean), [`Premises.substitute`](../verify/AtgCheck/FeedbackPremises.lean) |
| Transfer the correction and recover the identity | [`projection.project` and `recover`](../src/feedback_projection.zig) | [`Controller.cheap`](../verify/AtgCheck/FeedbackCheap.lean), [`Premises.diagonal`](../verify/AtgCheck/FeedbackPremises.lean) |

A public selector chooses either the identity branch or a retained key $(j_0,\xi,\tau_1)$. The old selector and descriptor form a **separate** pair. The side program checks the pair, the exponent and the emitted pins. Equal outputs from different pairs still contribute separately. In each `program.Program` list both ends of each rail first, followed by the side pins. The default worker kernel uses signed RAM. Set `workers.Limits.kernel` to `.tables` for direct evaluation of the same local checks.

## Choose a worker kernel

`workers.kernel` in the execution limits defaults to signed RAM. Use `.tables` for direct evaluation, `.{ .projected = .{} }` to remove irrelevant pins and tabulate a short rule, or `.{ .dictionary = image.code }` for a shared image of all signed three-input tables. [The dictionary example](pipeline.md#a-common-program-for-signed-gates) covers ownership, bit order, gate bounds and the proof for arbitrary source words. `Plan.steps` reports the reference RAM bound across kernels.

## Verify the hypotheses

- The source image is copied as data by [`dispatchCopy`](../src/controller.zig). The graph, public advice and catalog parameters are fixed before reading it.
- The [concentrator](../src/feedback_concentrator.zig) uses deterministic matchings through width 4096. `certify` checks universal hitting. Larger widths use seeded matchings with checked routes for each request. A universal check there can exhaust `max_subsets`.
- `model.evaluate` compares the graph and **all** settings before trimming. It checks unsigned path counts, $20E$ precision and the retained exponent range $[-30E,20E)$. Equation (15.2) has $20E$ divisibility and a $2^{-19E}$ absolute error.
- To check (15.1), use `projection.Family.fromStage` with a [descent report](descent.md) and the separate accelerator setting tables. `Observation.compare` checks the original slices, the internal sum at every old pair and the projected comparison. Call `price.cheap()` to require a strict saving. `projection.recover` checks the identity with $20E$ divisibility and a $2^{-18E}$ error.
- The exact replay is exponential. Limit graph enumeration, worker assignments, receipts, observation entries and visits separately. Symbolic budgets operate on exponents without allocating $V$ entries.

[Bridge.Placement.executes](../verify/AtgCheck/FeedbackBridgeLoaded.lean) proves execution for every read-only input when the placement satisfies `Good` and the code decodes to the installed firmware. Setting that input to the program itself gives `Bridge.Placement.self` and the equality $Z=I+F$.

[`Budget.impossible` and `Budget.next`](../verify/AtgCheck/Feedback.lean) use the current flat's price obstruction. The next-dimensional conclusion assumes that exclusion of the next flat provides the local constructions at arbitrarily large scales. [`Premises`](../verify/AtgCheck/FeedbackPremises.lean) lists the per-slice saving, comparison before trimming, path count and execution by one fixed program on arbitrary read-only inputs. The finite checks above validate supplied instances. A successful run alone establishes none of these uniform hypotheses.
