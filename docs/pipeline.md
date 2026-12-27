# From cube exclusion to self-application

The conditional argument in Sections 10–15 uses a single set of routing parameters across increasingly large instances. [`Platform.from_gap`](platform.md) chooses those parameters and derives `Supply` and `Install` given the local data below. The proof works with a hypothetical obstruction to a flat in dimension $k+1$. [OpenAI’s worker model](platform.md#witnesses-in-the-openai-model) admits a direct trace and deployment construction under that hypothesis for $k\ge 2$. Its parameters and graph types differ from those of the RAM board below.

| Question | What the library establishes | What the caller or a further proof must provide |
|---|---|---|
| How do tags become switch settings? | A valid partial matching extends to a permutation in each switch group. One geometric policy handles all tag permutations at every sufficiently large height. | Zig takes the exponent $W$ and the requested permutation. Lean's existence proof gives no computable threshold for choosing $W$ from a gap. |
| How much does the descent cost? | A uniform bound of $e h^\epsilon$ including switches, a common precision bound and a strict correction saving, assuming the local construction. | The [chosen board](platform.md#a-ram-board-at-every-large-scale) realizes the physical calls for a coefficient function. Joint compilation still needs a detectable correction and a cost bound for computing the coefficients. |
| How does the controller run on itself? | Compilation from signed local rules, correctness for every source word, then the exact identity $Z=I+F$ on the program itself. | The [report tests](platform.md#three-pin-tests-for-retained-settings) fit a physical worker for the binary catalog. The [source predicate archive](platform.md#a-common-board-for-boolean-functions-of-the-source) includes a digit test, a verified allocation and a common schedule. Arbitrary graph digits still need a construction. |

The [finite Zig construction](second-pass.md) selects a board and checks the controller on a supplied graph. The large-scale hypotheses in the table remain separate.

## From tags to switches

`tags[out]` gives the input index. `destination(in)` goes in the inverse direction. The example sends input 3 to output 0.

```zig
const std = @import("std");
const atg = @import("atg");

test "route four two-bit words" {
    const sw = atg.potential.probes.switches;
    const tags = [_]usize{ 3, 0, 2, 1 };
    var net = try sw.Network.compile(std.testing.allocator, &tags, 1, .paper, .{});
    defer net.deinit();
    try std.testing.expectEqual(0, try net.destination(3));
    const x = [_]u1{ 0, 0, 0, 1, 1, 0, 1, 1 };
    const y = [_]u1{ 1, 1, 0, 0, 1, 0, 0, 1 };
    try std.testing.expect(try net.accepts(2, &x, &y, &tags));
    try std.testing.expect((try sw.Heights.init(512, 2)).shorter(512));
}
```

[`Network.complete`](../src/probe_switch.zig) takes an existing partial route. The algorithm closes each open chain within its group and fixes unused slots. `tagsFor` materializes one group. The tests enumerate all 24 permutations on four words and check a sparse route at height 18. `Heights` works on logarithms when a full allocation exceeds machine limits. A small successful routing example need not reduce the height.

[`Positions.connected` and `spare`](../verify/AtgCheck/TagRouteComplete.lean) prove that completion preserves all requested edges and maps inactive slots to inactive slots. [`Express.unique`](../verify/AtgCheck/TagRouteTransport.lean) shows that the internal words are uniquely determined with zero padding precisely when the output satisfies the tag equation. The proof permits any valid completion of the occupied ports.

[`Hardware.scales`](../verify/AtgCheck/TagRouteAllHeights.lean) starts from `Mesh.Gap (k+1) gapBits`, a uniform squared-distance obstruction. It chooses $W$ with $\kappa W\ge 13$ and $p_0 W$ integral. For sufficiently large $M$, one kit and clock work across all sufficiently large $n$, every $g\ge n^2$ and the corresponding width $\lceil g^{1+\kappa}\rceil$. [`Enabled`](../verify/AtgCheck/TagRouteFromGap.lean) gives strictly smaller permutation groups, work at most a constant depending on $W$ times $2^g$, and a geometric policy with total below 6. This bounds the modeled subdivision work. It excludes the runtime of Zig's exhaustive checks.

The [optional routing tests](../tools/pipeline_stress.zig) check all 40,320 permutations of eight words and an 8,192-edge partial matching at height 18.

```sh
zig test -O ReleaseSafe --dep atg -Mroot=tools/pipeline_stress.zig -Matg=src/root.zig
```

## Accounting across heights

[`Protocol.descend`](../verify/AtgCheck/TagRouteDescent.lean) builds one Section 14 step from a Section 13 protocol. Its `Connection` includes the physical tensor restriction, the chosen isometries and the length and rebate bounds. Lean derives the discarded term price, the descriptor count and the shift estimate. The permutation alone does not determine these connections.

[`Factory`](../verify/AtgCheck/StageDescentFactory.lean) fixes the initial state and advances it without consulting the nonrail assignment. Its hypotheses include initial accuracy at $2048E$, a valid transition at each height, per-height charges, an accounting bound for the released graph and a bound on copied bits. The proof follows one state sequence, sums the charges and bounds the extra occupied bits by $L(n+1)^2$ per pass.

[`Platform.Result`](../verify/AtgCheck/FeedbackBridgeUniform.lean) uses one final graph for all nonrail assignments. At $h=2^n$ the number of passes $j$ and exponent $u$ are fixed before $n$. The graph plus switches fits $eh^\epsilon$, occupies at most $jL(n+1)^2$ bits and supports the required integral replica count. For each assignment the difference is $C+G+L_{\rm err}$, where

- $C$ has price at most $(2-\delta/2)E$ and entries in $2^{-e h^u}\mathbb Z$.
- $G$ has entries in $2^{1000E}\mathbb Z$.
- Every entry of $L_{\rm err}$ has absolute value at most $2^{-1000E}$.

The proof bounds the constructed circuit in the paper's model. The [Zig contraction](descent.md) can enumerate exponentially many assignments.

## A common program for signed gates

A worker can use `.projected` to tabulate a small set of relevant pins or `.dictionary` to multiply a list of signed tables. The second option avoids building a truth table on the union of the pins.

```zig
test "a local signed check reads the last bit of its own image" {
    const rom = atg.controller.dictionary;
    const Check = atg.controller.factor.Check;
    var image = try rom.Image.init(std.testing.allocator, rom.size);
    defer image.deinit();
    const op = try Check.init(&.{.{ .private = rom.size - 1 }}, &.{ 1, -1 });
    try std.testing.expectEqual(-1, try image.self(&.{op}, &.{}, &.{}));
    try std.testing.expectEqual(1, try image.self(&.{ op, op }, &.{}, &.{}));
}
```

[The image](../src/feedback_dictionary.zig) uses 104,976 logical bits, stored as a slice of `u1`. The first pin is the high bit of a row index. Encode $0,+1,-1$ by $0,1,2$ and number each table by $\sum_{i=0}^7 d_i3^i$. Address $2(8t+i)$ stores presence and the next address stores negativity. [Lean](../verify/AtgCheck/FeedbackBridgeDictionary.lean) proves injectivity of this encoding and exact lookup. The image fits $h^2$ bits for $n\ge 9$. This threshold concerns only the image.

To use the lookup kernel in [`controller.execution.self`](feedback.md), set `limits.workers.kernel = .{ .dictionary = image.code };`. Keep the image alive and immutable until all plans have been released. `Image.self` binds the local private input to this image. The outer Zig controller continues to read its own RAM source. The two self-application tests cover different interfaces.

[`Product.circuit`](../verify/AtgCheck/FeedbackBridgeProduct.lean) compiles $r$ signed three-input tables to at most $103r+1$ Boolean gates with registers 0–7. The corresponding board needs room for $412r+12$ commands and $412r+11$ steps, with address bounds checked separately. These counts describe Lean's circuit compiler. The list of table indices, pin assignments and communication routes is still part of the advice.

[The pin compiler](../verify/AtgCheck/FeedbackBridgePins.lean) assigns each required copy, padding bit and old report check to one worker. `Fields.compile` combines these checks with the signed jobs. Its total table count is the number of rail copies, padding bits and report checks plus the sum of the per-job table counts. The report checks must recognize precisely the encodings with the requested exponent. The identity branch compares every bit at each port with a fixed port of the same label, assuming an injective letter encoding and readable addresses. These are total counts. A separate load bound is required for each worker.

[`Link.Guards`](../verify/AtgCheck/FeedbackBridgeGuards.lean) separates a prefix of transmission checks from the signed job scores. For a valid trace every prefix contributes one and the suffix must compute its assigned packet. If all prefixes pass, the assignments must recover a valid old pair. The proof uses injectivity to recover it uniquely. A failed prefix kills that worker's contribution, even if the others pass. [`Processor.Routed.universal`](../verify/AtgCheck/FeedbackBridgeRouted.lean) compiles this arrangement for every read-only input. Substituting the shared program gives `Routed.self`.

## Where the contradiction enters

[`Bridge.extend`](../verify/AtgCheck/FeedbackBridgeInduction.lean) assumes the current price, the width margin, subpolynomial descriptor growth and a local construction `make`. Under exclusion of the next flat, it obtains a gap, chooses the routing hardware and combines the local constructions at arbitrarily large scales with the Section 15 obstruction. This proves the next flat **conditional on `make`**. The [platform construction](platform.md) reduces these obligations to signed transitions and local second-pass data. A family supplying those data at arbitrarily large scales is still required. Using the final flat theorem to dismiss the gap would provide no algorithm for building either one.

Run `zig build test` and `zig build verify-negative`. [Generated cases](../tools/pipeline_cases.zig) compare sample rows, destinations, symbolic heights, signed table encodings and self-application against Lean. They complement the abstract proofs. Full Zig execution semantics remain outside this check.
