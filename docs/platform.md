# Constructing Supply and Install

[`Platform.from_gap`](../verify/AtgCheck/PlatformCompile.lean) chooses one routing kit using the squared cube gap. Given the local data below, it constructs `Supply` and `Install` on the same board, obtains a compressed successor in that board's archive and proves the [size, price and self-application bounds](pipeline.md#accounting-across-heights). The theorem fixes the scale threshold before quantifying over platforms.

**The construction is conditional.** Neither the gap nor the numeric size of a graph currently produces the local data. The proof uses classical choices of witnesses. It does not implement a Zig algorithm to find a machine or a second compression from the gap.

| Lean input | What it must contain | What Lean constructs |
|---|---|---|
| `Platform.Sources` | One `Machine` per eligible starting graph, with a single initial compression and a local transition for each enabled height | A coherent sequence of signed stages, the discarded tensor restrictions, cumulative gate and bit bounds, and `Platform.Supply` |
| `Platform.Targets` | One `Dispatch.Second` for each stored successor satisfying `Fits` | The reduction for all short exteriors, worker assignments, tape permutations, a bounded interpreter and `Platform.Install` |

## Signed transitions

[`Machine`](../verify/AtgCheck/PlatformSupply.lean) accepts a rational representation of the starting values and a Section 10 substitution certificate at precision $2048E$. Each transition chooses one next state for all nonrail inputs. It receives the permutation policy at the actual height $g_i$ and width $\lceil g_i^{1+\kappa}\rceil$.

1. [`Invocation`](../verify/AtgCheck/PlatformCall.lean) fixes the tagged program, its public settings, the budget and the signed exterior maps. Its input and output must agree with the two adjacent states.
2. [`Patch.connect`](../verify/AtgCheck/PlatformSplice.lean) contracts the translated cells with binary wires and local factors. The sign check includes the descriptor selector. The proof sums the edge lengths on each rail and derives the tensor restriction used by `Protocol.descend`. One patch works across the discarded settings of the same descriptor.
3. `Machine.tally` bounds the final cost by adding the initial charge and each local increment. After $i$ transitions the occupied bit count grows by at most $iL(n+1)$. The final graph must exist in the archive with the specified values and within both counts.

The unresolved step is to synthesize the initial signed compression and each call, including its local pin maps, length estimates, catalyst counts, shifts and graph storage, for the full family of input graphs. `Enabled` provides the routing policy. A transition still has to implement that policy.

## The second compression

[`Passes.combine`](../verify/AtgCheck/PlatformBatch.lean) takes substitution paths for a single old exponent, port and output coordinate at a time. Every branch uses the same round parameters. If a round allows $M$ total absolute weight and there are at most $2^b$ exterior pairs, a per-branch cap $C$ with $2^b C\le M$ suffices. The proof reindexes all paths and preserves multiplicity even when two old pairs agree on every pin.

[`Menu.catalog`](../verify/AtgCheck/PlatformMenu.lean) combines the old exponent and the public setting into a label. It adds $4h+2$ bits for the exponent. `Menu.room` proves eventual header capacity for a subpolynomial setting width on the $h$ scale. `Menu.exact` handles a signed task expansion valid at every port without further substitution rounds. The graph traffic and worker caps still apply to that expansion.

[`Dispatch.eventual`](../verify/AtgCheck/PlatformAllocation.lean) uses the allocation theorem for job tables satisfying `Budget.Caps`. Each retained setting gets an assignment before reading any source or witness. [`Dispatch.transfer`](../verify/AtgCheck/PlatformTape.lean) turns the interval assignment into a permutation of the full bit tape. `owners` and `copies` verify the endpoints and the bit carried at a given offset. For a worker with $r$ local tables the compiler reserves $412r+12$ commands and $412r+11$ steps.

[`Second.install`](../verify/AtgCheck/PlatformInstall.lean) builds the script, plan and controller from these choices. Its inputs still include the task catalog, per-port paths, message bounds, rail addresses, a local rule list for each assignment, charges against the job table and proofs for the report fields and each job. The same instruction list must realize those checks for every source. The board must have sufficient command, clock and address capacity. The `Chip` conditions are lower bounds on available resources. They do not prove an upper bound on the cost of constructing the board itself.

## Why the platform matters

The [archive interface](../verify/AtgCheck/FeedbackBridgeArchive.lean) permits arbitrary state types. The [board interface](../verify/AtgCheck/FeedbackBridgeBoard.lean) requires only a positive command count. Two [checked examples](../verify/Examples/PlatformLimits.lean) show what can go wrong.

- `noStorage` keeps the board and replaces the successor type with the empty type. At a positive scale with $\epsilon<A$ and the stated routing and threshold hypotheses, `Supply` would produce a successor smaller than the initial graph. Such an archive has no successor.
- `tooSmall` gives the board a single command slot and stores a zero graph. At all sufficiently large scales that graph fits the size and replication bounds. Every available controller engine needs at least 12 command slots. Consequently `Install` fails.

These examples rule out a uniform constructor for arbitrary archives and boards under the indicated operational assumptions. They leave open the existence of a suitable family of platforms for the paper's conditional argument.

Run `zig build verify-negative` for the main theorem and its axiom audit. With the [Lake dependencies](../verify/README.md) installed, check the examples separately.

```sh
cd verify
lake build AtgCheck.PlatformCompile
lake env lean -DautoImplicit=false -DwarningAsError=true Examples/PlatformLimits.lean
```
