# atg-zig documentation

Start with the [demo](getting-started.md#run-the-demo-and-tests) if you have Zig 0.16.0 installed.

| Goal | Guide |
|---|---|
| Calculate from a JSON file or stdin | [Command line](cli.md) |
| Generate settings, size a board and replay the controller | [Finite second pass](second-pass.md) |
| Compile a graph digit and reuse its checks | [Signed RAM worker](report-worker.md) |
| Call the library from another project | [Setup and first calculation](getting-started.md#use-atg-zig-in-another-project) |
| Compute widths and per-copy lower bounds | [Geometry and stability](width.md) |
| Compare labeled point configurations | [Isometric placements and tensor prices](hilbert.md) |
| Verify dyadic approximations | [Comparison and short tests](comparison.md) |
| Compute the integer profile for Theorem 6.1 | [High-precision lower bounds](high-precision.md) |
| Lift a high-precision approximation | [Subsequences and integral test rows](lifting.md) |
| Move tensor indices between placements | [Signed interpolation](movement.md) |
| Find the determining sets of a signed tensor | [Boundary flux](flux.md) |
| Construct and decode signed tile boundaries | [Two-error bound and lattice checks](tiling.md) |
| Build signed wire substitutions | [Wire templates and products](templates.md) |
| Compute beyond 128 bits | [Multiprecision contractions](wide.md) |
| Substitute weighted templates in a signed program | [Precision and path counts](substitution.md) |
| Pack sparse inputs or lift a fixed sorter | [Graph advice and sorting](sorting.md) |
| Check short task traces in packets | [Dictionary windows and memory logs](task-packets.md) |
| Schedule a family of packet verifiers | [Block caps and cyclic placement](islands.md) |
| Generate a signed RAM from task settings | [Direct programs, path sums and processor checks](island-ram.md) |
| Compile a signed RAM with exact permutations | [Tagged sorting and the uniform circuit](tag-ram.md) |
| Scan delayed RAM accesses through packed permutations | [Delayed sorting and memory verification](delayed.md) |
| Inspect the local proofs and the missing inputs for Sections 14–15 | [Constructing Supply and Install](platform.md) |
| Compile permutations and trace the assumptions in Sections 10–15 | [From cube exclusion to self-application](pipeline.md) |
| Compress a circuit | [Zig examples and results](compression.md) |
| Pack and replace six-point wire groups | [Rational grids, slots and energy](shrink.md) |
| Construct six local maps and sum the ordered term choices | [Six-point values](motif.md) |
| Start with replicated gates and subdivide loops | [Initial value graph and regularization](factor-source.md) |
| Restore degree and carry shared cuts between stages | [Value-preserving changes of layout](factor-lift.md) |
| Search for cheaper RAM programs and eliminate forced bits | [Bounded schedule search](chain.md#search-for-a-shorter-execution) |
| Compose graph changes and keep discarded terms executable | [Successive substitutions and RAM output](chain.md) |
| Assemble the whole graph and enumerate the local digit levels | [Graph substitution](factors.md) |
| Compile histograms and digit reports over all graph blocks | [Six-point reports](shrink-reports.md) |
| Derive a fixed-degree family from cube exclusion | [Poincaré graphs](poincare.md) |
| Track the load of repeated wire substitutions | [Contributor lists and excess loads](dose.md) |
| Mix lanes without enumerating every shear | [Short lists and Walsh bias](lanes.md) |
| Choose one transform using reports from multiple blocks | [Public and private load checks](load-reports.md) |
| Regroup a layout and check shared cuts | [Binary trees and bit recovery](repack.md) |
| Find a grouping and block prefix that halve a load | [Correction budgets and load induction](halving.md) |
| Check cut widths and total traffic over several rounds | [Communication and size thresholds](rounds.md) |
| Restore ternary tables after local sums | [Common levels and sparse gaps](planes.md) |
| Compile replicated gates into bounded tasks | [Messages, dictionaries and signed paths](tasks.md) |
| Verify the exterior sum after substitution | [Graph blocks and path counts](task-sum.md) |
| Select and check chains of distance probes | [Local distance probes](probes.md) |
| Route fields through a port graph | [Port routing and symbolic sizes](ports.md) |
| Execute the descent through decreasing tag heights | [Stage changes and error accumulation](descent.md) |
| Run the self-referential controller | [Selector copies, trace projection and rail identity](feedback.md) |
| Check conditional acceleration and feedback | [Lean guarantees and parameters](acceleration.md) |
| Replay multiprecision stages and check the final identity | [Rail recovery](rail-replay.md) |
| Check errors and wiring substitutions | [Finite compression](finite-acceleration.md) |
| Verify number field transfer and local corrections | [Polynomial charts, sampling and traces](transfer.md) |
| Check the cost of a two-phase circuit | [Finite and asymptotic circuit bounds](circuit.md) |
| Compute cut ranks and Gaussian integrals of abelian codes | [Appendix A](appendix-a.md) |
| Evaluate signed exterior powers and estimate their limiting score | [Appendix B](appendix-b.md) |
| Look up a theorem, lemma or definition | [Results by number](results.md) |
| Find the code for a paper equation | [Paper-to-code reference](coverage.md) |
| Check Zig source against an operational model | [Source-level proofs](zig-semantics.md) |
| Check a proof | [Verification scope](verification.md) · [Run Lean](../verify/README.md) |

[Project overview](../README.md)
