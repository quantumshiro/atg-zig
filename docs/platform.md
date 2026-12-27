# Constructing Supply and Install

[`Platform.from_gap`](../verify/AtgCheck/PlatformCompile.lean) chooses one routing kit using the squared cube gap. Given the local data below, it constructs `Supply` and `Install` on the same board, obtains a compressed successor in that board's archive and proves the [size, price and self-application bounds](pipeline.md#accounting-across-heights). The theorem fixes the scale threshold before quantifying over platforms.

**Two different models are involved.** [The OpenAI compiler](#witnesses-in-the-openai-model) produces both stages from the gap for its own worker and graph types. On the [chosen RAM board](#a-ram-board-at-every-large-scale), Lean proves both stages for [Boolean functions of the source](#a-common-board-for-boolean-functions-of-the-source) and identifies a necessary correction for joint compilation starting from the boot network. Both constructions use classical choice. They give no Zig runtime bound for finding witnesses.

| Lean input | What it must contain | What Lean constructs |
|---|---|---|
| `Platform.Sources` | One `Machine` per eligible starting graph, with a single initial compression and a local transition for each enabled height | A coherent sequence of signed stages, the discarded tensor restrictions, cumulative gate and bit bounds, and `Platform.Supply` |
| `Platform.Targets` | One `Dispatch.Second` for each stored successor satisfying `Fits` | The reduction for all short exteriors, worker assignments, tape permutations, a bounded interpreter and `Platform.Install` |

For a runnable [finite second pass](second-pass.md), Zig generates the settings and the board together. [PlatformCover](../verify/AtgCheck/PlatformCover.lean) proves the exact sum and cost of the disjoint three-pin checks. Its cost can grow exponentially in the number of relevant bits.

## Witnesses in the OpenAI model

[Acceleration.compile](../verify/AtgCheck/PlatformWitness.lean) takes $k\ge 2$ and `Mesh.Gap (k+1) g`. It provides a compiler at all sufficiently large OpenAI scales in the nested order $M,R_0,R,dS$. `cofinal` gives a scale with $dS$ above any requested minimum. The proof uses the intermediate construction lemmas directly. It never invokes the final flat theorem to eliminate the gap.

- [Builder.stream](../verify/AtgCheck/PlatformTrace.lean) starts with any taggable worker and partition. The trace contains a signed block representation and a spliced grid at each step. Its type forces the next input to be the previous compiled output. `Trace.correct` proves the accumulated error, price and denominator bounds on that same trace.
- [Cycle.roster](../verify/AtgCheck/PlatformRoster.lean) builds tasks, a dictionary key and a worker plan for every prepared graph. For any contributing roster, `RosterProof.route` gives the unique assignment transcript, balanced load, collision-free seats and sockets, the local job keys and the exact input addresses. One placement works for every exterior.
- [Compiler.loop](../verify/AtgCheck/PlatformWitness.lean) feeds the test of that same fast circuit to the second compiler and loads the resulting plan into its own test. `Loop.cancel` proves the return-rail estimate with precision $rE$.

OpenAI uses `Scale.Taggable`, `Scale.Prepared` and `Scale.Plan`. The local predicates quantify over `Board.Archive`, `Platform.Machine` and `Dispatch.Second`. In particular, a table lookup at an exterior coordinate is a mathematical function. A local RAM program needs addresses and a cost bound for obtaining its value.

## A RAM board at every large scale

[Rig.from_gap](../verify/AtgCheck/PlatformFamily.lean) chooses a common routing kit, descent configuration and pass count. At each sufficiently large scale it cycles through the coordinate unit vectors in dimension $b.k$ and places the two endpoints of each axis at opposite vectors. [Rig.board](../verify/AtgCheck/PlatformRig.lean) assigns $m=b.k\,b.p(n)$ axes per worker with $E=Tm$. Each worker has $2m$ rail pins, $h+14$ bits per word, $824m+12+P(A,n)$ command slots, $b.L(n)$ steps and a bucket of size $b.pw(n)$. Lean checks the address space and the time to compare the rails.

The same board admits two different readings of a stored digit $d$. Every digit function fits the declared size and replication bounds in both archives.

| Archive | Coefficient | Result at all sufficiently large scales |
|---|---|---|
| [Rig.store](../verify/AtgCheck/PlatformImage.lean) | $d$ | Sources and Supply hold. The rounded boot graph precludes Targets. |
| [Rig.lifted](../verify/AtgCheck/PlatformCut.lean) | $2^{V^4+2z}d$ with $z=20E$ | Targets holds. Every term vanishes in the second reduction, leaving only the physical identity branch. |

### A common board for Boolean functions of the source

[Setting the input bits](../examples/json/parity.json) lets you try the simplest case. Run `zig build cli -- eval examples/json/parity.json`. The source word `[1,0,0]` has odd parity, so the retained digit is one. With `[1,1,0]` it is zero.

[Rig.predicates_from_gap](../verify/AtgCheck/PlatformCompatible.lean) chooses the kit, clock, pass count and board under the gap hypothesis. At every sufficiently large scale it applies [Rig.together](../verify/AtgCheck/PlatformSampleCalls.lean) for the same archive. Every stored state fits, has a physical machine at all enabled heights, and admits an installation. The first machine preserves the stored state. The second pass uses a real retained branch.

A stored state is any Boolean function of the $d=h^2$ source bits. Its coefficient equals the table value when the incoming tape is all zero and vanishes elsewhere. The coefficient is independent of the rail coordinate and firmware. The graph sums over all valid tapes. Any permutation sends the zero tape to itself, and no other tape can map to zero. Thus exactly one tape can contribute. [Sample.wordValue](../verify/AtgCheck/PlatformSample.lean) proves this for every output, source and coordinate, including the output after loading the firmware.

There are two compilation methods.

- [Rig.truth](../verify/AtgCheck/PlatformWordBoard.lean) accepts any Boolean function of the source. For each old exponent, [Source.expand](../verify/AtgCheck/PlatformWord.lean) creates one public setting for each accepting word. A setting uses $d$ unary comparisons. Exactly one matches on an accepting input and all give zero otherwise. The empty function has no accepting words. [Source.recipe](../verify/AtgCheck/PlatformWordRecipe.lean) reserves $d$ additional header bits. The catalog can have $2^d$ entries for a single exponent. Its generation time and full storage are outside the local execution bound.
- [Rig.sampled](../verify/AtgCheck/PlatformSampled.lean) uses one three-pin test per retained binary digit when only three source positions matter. [Rig.retained](../verify/AtgCheck/PlatformSampled.lean) shows that the old exponent zero and output exponent zero recover the truth table. The source machine for the full predicate archive uses a single coefficient path.

| Construction | Verified guarantee |
|---|---|
| [Loopback.table](../verify/AtgCheck/PlatformLoopback.lean) and [route](../verify/AtgCheck/PlatformLoopRoutes.lean) | Each worker keeps its original rail intervals and has one reporting job. A local message of length $l$ per worker gives exactly $L=T l$ active bits. Every load coordinate is balanced. |
| [Dispatch.cluster](../verify/AtgCheck/PlatformOutlet.lean) | On any allocated tape, if $T r$ bits fit, some worker can read $r$ distinct bits. Contiguous addresses are unnecessary. |
| [Panel.fields](../verify/AtgCheck/PlatformPanel.lean) and [charge](../verify/AtgCheck/PlatformCharge.lean) | The report checks run on that worker. Each padding bit is tested by its own worker. For $2r+1$ report bits with $r+2$ report tests and at most $r+1$ job tests, [Plan.pay](../verify/AtgCheck/PlatformLoopCode.lean) bounds the total by $L+2$ tables, costing at most $412(L+2)$ instructions plus the fixed interpreter overhead. |
| [Loopback.caps](../verify/AtgCheck/PlatformLoopBounds.lean) and [fits](../verify/AtgCheck/PlatformLoopPlan.lean) | A conservative bill of $412(L+2)$ for each reporting job fits the table caps and per-worker bounds under slow descriptor growth. Each selector uses the same allocation. |
| [Plan.install](../verify/AtgCheck/PlatformLoopRun.lean) | Combine the identity branch, report checks and digit gate into one controller. Each selector has one schedule for all source words. The installation yields the exact self-application identity. |

**Scope.** The proof gives `Platform.Install` by selecting an assignment and verifying it. The stronger `Platform.Targets` interface asks for tests for every admissible assignment of the layout. The local machine takes an existing stored state (`some s`). Extending `Platform.Sources` to the initial network (`none`) would require turning its outputs into suitable states with the prescribed correction. These two obligations remain open. The Zig parity example uses word comparisons on the three relevant pins. Changing `lowering` to `cover` uses a single three-pin gate. It does not search for the scale threshold or the routing kit.

### What the first pass pays for

[Rig.machine](../verify/AtgCheck/PlatformSourceBoard.lean) reduces the integer value modulo $2^{4096E}$. A digit $d$ is the sum of indicators $[i<d]$ over $4096E$-bit indices. The [two wires per axis](../verify/AtgCheck/PlatformCenter.lean) compare the exterior bits with their copies at the center. Only the matching copy contributes. [Center.jobs](../verify/AtgCheck/PlatformRound.lean) chooses an integer number of tagged jobs so their volume $U$ lies between the scheduled volume and twice that volume. The next volume covers $U$, $2E$ endpoints and $4098E$ path bits.

[Center.invoke](../verify/AtgCheck/PlatformSignal.lean) uses identity tags at depth zero. Each height preserves the residue. The archive stores a function of the input and exterior coordinate. Its size field counts the path bits for **one coefficient**. It omits the space for a table of all coefficients and the cost of computing an entry. This proof gives no Zig evaluation time bound.

### Why the two passes cannot be combined here

[Rig.blocked](../verify/AtgCheck/PlatformJoint.lean) exhibits a fitting graph in the first archive for which even a single second pass is impossible. [Installation.requires_correction](../verify/AtgCheck/PlatformCorrection.lean) applies to any board at sufficiently large scales with slow descriptor growth. If the graph agrees with the network up to a multiple of $2^{920E}$ and an error of at most $2^{-920E}$ at every input and coordinate, the controller preserves enough accuracy to contradict its own identity $Z=I+F$. This argument uses no price hypothesis.

[Platform.remainder](../verify/AtgCheck/PlatformRemainder.lean) applies the result to Theorem 9.1 under the routing, alignment, growth and rate hypotheses. If both interfaces hold, descent produces a fitting successor and a particular input and coordinate where every allowed decomposition $x-y=C+G+L$ satisfies

$$
\forall g\in 2^{1000E}\mathbb Z,\qquad |C-g|>2^{-1000E}.
$$

A joint construction therefore needs a genuine correction in the first pass. Increasing the ROM or changing the addresses of the rounded graph cannot close this gap.

## Signed transitions

[`Machine`](../verify/AtgCheck/PlatformSupply.lean) accepts a rational representation of the starting values and a Section 10 substitution certificate at precision $2048E$. Each transition chooses one next state for all nonrail inputs. It receives the permutation policy at the actual height $g_i$ and width $\lceil g_i^{1+\kappa}\rceil$.

1. [`Invocation`](../verify/AtgCheck/PlatformCall.lean) fixes the tagged program, its public settings, the budget and the signed exterior maps. Its input and output must agree with the two adjacent states.
2. [`Patch.connect`](../verify/AtgCheck/PlatformSplice.lean) contracts the translated cells with binary wires and local factors. The sign check includes the descriptor selector. The proof sums the edge lengths on each rail and derives the tensor restriction used by `Protocol.descend`. One patch works across the discarded settings of the same descriptor.
3. `Machine.tally` bounds the final cost by adding the initial charge and each local increment. After $i$ transitions the occupied bit count grows by at most $iL(n+1)$. The final graph must exist in the archive with the specified values and within both counts.

[Display.rational and Display.launch](../verify/AtgCheck/PlatformNumerical.lean) now supply the scalar initial reduction for every archive entry, including the boot network. [Platform.sources](../verify/AtgCheck/PlatformItinerary.lean) converts a sequence of physical calls starting from this value into a machine with generated states and cumulative counters. The unresolved step is realizing that sequence within the budget, including the pin maps, length estimates, catalysts, shifts and graph storage. `Enabled` provides the routing policy. A transition still has to implement that policy.

## The second compression

[Dispatch.universal](../verify/AtgCheck/PlatformNumerical.lean) supplies a bounded catalog and substitution paths for every stored graph at sufficiently large scales. It works for arbitrary finite port and input types. The same parameters cover every allowed exterior, including repeated ports.

The [dyadic reduction](../verify/AtgCheck/PlatformDyadic.lean) writes the signed numerator $v$ at denominator $2^R$ as

$$
2^{-R}v=2^{-R}(v\bmod 2^{R+2z})+2^{2z}\left\lfloor v/2^{R+2z}\right\rfloor .
$$

Two weighted paths in one round retain the residue and remove the high multiple. For launch, $R=V^3$ and $z=2048E$. For the second pass, $R=V^4$ absorbs every old shift and $z=20E$. The [catalog](../verify/AtgCheck/PlatformPaths.lean) indexes a residue bit and an old exponent with $8h+4$ bits. Each [unary task](../verify/AtgCheck/PlatformBit.lean) has zero internal message bits. Its external input is a digit of the graph value. Forming this digit can be expensive. The proof bounds the catalog header and internal traffic, leaving the cost of computing the digit to the physical implementation. The substitution parameters use a finite maximum of branch weights, with no uniform bound on that maximum.

[BitTask.gate_iff](../verify/AtgCheck/PlatformReadout.lean) constructs a three-pin truth table whenever equal observed triples require equal results. [Link.Projection.possible](../verify/AtgCheck/PlatformGuards.lean) characterizes when a conjunction of checks recognizes the old reports. Each invalid word must have a projection that no valid word shares. [Platform.targets](../verify/AtgCheck/PlatformSynthesis.lean) then constructs `Dispatch.Second` from a placement, addresses, these separation and readability conditions, and agreement of the generated schedules across sources. This particular compiler is sufficient. Other implementations could use more gates or different task catalogs.

[`Passes.combine`](../verify/AtgCheck/PlatformBatch.lean) takes substitution paths for a single old exponent, port and output coordinate at a time. Every branch uses the same round parameters. If a round allows $M$ total absolute weight and there are at most $2^b$ exterior pairs, a per-branch cap $C$ with $2^b C\le M$ suffices. The proof reindexes all paths and preserves multiplicity even when two old pairs agree on every pin.

[`Menu.catalog`](../verify/AtgCheck/PlatformMenu.lean) combines the old exponent and the public setting into a label. It adds $4h+2$ bits for the exponent. `Menu.room` proves eventual header capacity for a subpolynomial setting width on the $h$ scale. `Menu.exact` handles a signed task expansion valid at every port without further substitution rounds. The graph traffic and worker caps still apply to that expansion.

[`Dispatch.eventual`](../verify/AtgCheck/PlatformAllocation.lean) uses the allocation theorem for job tables satisfying `Budget.Caps`. Each retained setting gets an assignment before reading any source or witness. [`Dispatch.transfer`](../verify/AtgCheck/PlatformTape.lean) turns the interval assignment into a permutation of the full bit tape. `owners` and `copies` verify the endpoints and the bit carried at a given offset. For a worker with $r$ local tables the compiler reserves $412r+12$ commands and $412r+11$ steps.

[Bank.layout](../verify/AtgCheck/PlatformRails.lean) generates the identity branch on a board with a new rail input map. For any $m$ with $Tm\ge E$, it assigns the $E$ axes to distinct worker slots, using two pins per slot. `Bank.mapped` verifies both reads for every source and tape. The generated schedule uses exactly $2E$ equality checks in total and at most $2m$ per worker. Hence $824m+12$ command slots and $824m+11$ steps per worker suffice for this branch. The remaining loads, chip bounds and job checks are separate. Changing the input map also changes the boot network, so the source proof must use the new board.

[`Second.install`](../verify/AtgCheck/PlatformInstall.lean) builds the script, plan and controller from these choices. Its inputs still include the task catalog, per-port paths, message bounds, rail addresses, a local rule list for each assignment, charges against the job table and proofs for the report fields and each job. The same instruction list must realize those checks for every source. The board must have sufficient command, clock and address capacity. The `Chip` conditions are lower bounds on available resources. They do not prove an upper bound on the cost of constructing the board itself.

### Three-pin tests for retained settings

[Catalog.checker](../verify/AtgCheck/PlatformReportBudget.lean) fixes an old exponent and encodes the old label and descriptor together. The encoding works across all scripts and source words for that catalog. Set $r$ equal to the catalog bit count plus the descriptor bit count plus two. The encoder uses $2r+1$ checked bits and $r+2$ tests, each reading three pins.

[Scan.build](../verify/AtgCheck/PlatformScan.lean) reads the binary digits of the number of matching pairs. A step doubles the live assignments and adds one if the digit is set. A separate idle assignment supplies this extra branch. The last test excludes the idle assignment. [Report.compile](../verify/AtgCheck/PlatformReports.lean) bijects the matching pairs with the live assignments and extends the encoding injectively to the other pairs. This includes empty fibers and repeated exponents.

For a bounded catalog and slow descriptor growth, [report_budget](../verify/AtgCheck/PlatformReportBudget.lean) proves that the graph bits and report fit the tape limit together and $412(r+2)+12\le B$ for all sufficiently large scales. This last inequality covers the report tests alone. [Report.addresses](../verify/AtgCheck/PlatformScanner.lean) generates the checks given access to the specified triples and padding bits. The full schedule adds one test per padding bit and all job instructions.

For the dyadic binary catalog, [Socket.generated](../verify/AtgCheck/PlatformMount.lean) constructs a physical output for every setting. Each job has zero free graph bits. [Socket.place](../verify/AtgCheck/PlatformSocket.lean) extends the map from one worker's bucket to the first copy of the tape to a permutation. Every report and padding bit is readable on that worker for any source. The [capacity proof](../verify/AtgCheck/PlatformSocketSize.lean) includes all padding and one additional three-pin table for the digit. Across $T$ workers, the conservative command bound for a single setting is at most $B$.

The direct output reserves space for a digit test. The [source predicate construction](#a-common-board-for-boolean-functions-of-the-source) uses the allocator, generates that test and shares the schedule across all sources. For general graphs, the cost of computing the accepted digit remains open. The identity branch has its own ROM requirement, discussed below.

## Why the platform matters

The [archive interface](../verify/AtgCheck/FeedbackBridgeArchive.lean) permits arbitrary state types. The [board interface](../verify/AtgCheck/FeedbackBridgeBoard.lean) requires only a positive command count. The [checked examples](../verify/Examples/PlatformLimits.lean) isolate storage, command capacity and input visibility.

- `noStorage` keeps the board and replaces the successor type with the empty type. At a positive scale with $\epsilon<A$ and the stated routing and threshold hypotheses, `Supply` would produce a successor smaller than the initial graph. Such an archive has no successor. `noSources` rules out the local machine family on that archive.
- `tooSmall` gives the board a single command slot and stores a zero graph. At all sufficiently large scales that graph fits the size and replication bounds. Every available controller engine needs at least 12 command slots. Consequently `Install` fails. More generally, `noTargets` rules out `Targets` on the zero-graph archive whenever the positive per-worker command count satisfies $T\cdot\mathrm{commands}\le B$.
- `disconnected` keeps the ROM and clock and makes every rail input constant. Two distinct frame letters then have identical observations, so the required injective encoding cannot be read for any fitting graph.

`counterexamples_from_gap` selects a routing kit from the gap. At the same sufficiently large scales, every platform can be modified to give an empty archive where `Sources` fails and a disconnected zero-graph board where `Targets` fails for any positive command count. This uses the scale alignment and $\epsilon<A$. It needs no Section 15 price hypothesis. The examples concern universal quantification over hardware. They do not rule out a construction that chooses its own hardware.

Two further checks concern the full family.

- [Platform.target_capacity](../verify/AtgCheck/PlatformCapacity.lean) counts the current unrolled identity branch. With a fitting successor, `Targets` forces at least $824E+12T$ total command slots and $824E+11T$ total clock steps. This exceeds the auxiliary allowance $B$ on aligned scales. The existing `Chip` uses that allowance as a lower bound. Imposing it as an upper bound on all ROM would rule out this compiler.
- [Platform.blocked and boundary_from_gap](../verify/AtgCheck/PlatformBoundary.lean) use the Section 15 obstruction. Assume a current rational price, the width margin, slow descriptor growth, aligned parameters and $\epsilon<A$. The gap gives a routing kit. For sufficiently large scales and every pass count above the chosen threshold, either some eligible input has no machine or a fitting successor has a bounded numerical reduction but no installation. If `Sources` holds, the latter successor is produced by descent with its saving bound. This is the contradiction step of the conditional argument. It does not establish that a gap can occur or that an appropriate physical construction follows from it.

Run `zig build verify-negative` for the main theorem and its axiom audit. With the [Lake dependencies](../verify/README.md) installed, check the examples separately.

```sh
cd verify
lake build AtgCheck.PlatformFamily AtgCheck.PlatformMount AtgCheck.PlatformWitness
lake env lean -DautoImplicit=false -DwarningAsError=true Examples/PlatformLimits.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Examples/PlatformChecks.lean
```
