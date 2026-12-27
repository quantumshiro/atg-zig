# Conditional acceleration and feedback

[Theorem 9.1](results.md) concerns a hypothetical failure of the next flat. The argument ultimately rules out that failure. A user of the Zig library can run finite searches and replay the results independently of that hypothesis.

For the paper's elementary factors, [the proof across Sections 10–15](pipeline.md) separates the geometric policy, the signed stages and the final installation. The worker bounds below use OpenAI's scale conventions.

## What the Lean proof supplies

Fix $k\ge 2$. Suppose that every modular price on the corners of a $(k+1)$-cube misses some squared distance by more than $2^{-g}$. [Mesh.missing_iff](../verify/AtgCheck/Mesh.lean) relates existence of such a g to exclusion of the next flat. The following proofs use the gap directly or apply the corresponding conditional upstream theorem.

1. [Cycle.compressed](../verify/AtgCheck/GeometricCycle.lean) constructs a [port mesh](ports.md) with explicit size and closes a cycle of shrinking and restoring the degree. OpenAI’s `Tune.compressed` then bounds the potential of a run starting from any prepared graph. `Cycle.feedback` obtains one taggable worker that can approximate all those graphs via plans.
2. [Acceleration.partial_sum](../verify/AtgCheck/Acceleration.lean) opens the substitution used by OpenAI at each level. A discarded summand is a power of two times an integer. The safe exponent bound fits the same grid at every level. This proves the denominator bound even when all levels discard terms. The sum through stage i has a reserve of $S-i$ error bits.
3. [Certified.split](../verify/AtgCheck/CertifiedSpeed.lean) gives one simultaneous witness for all assignments x to a fixed worker. For every fixed setting of the nonrail data, the price bound holds for every compatible socket layout and every OpenAI exact price on these points.
4. [self_application](../verify/AtgCheck/CertifiedSpeed.lean) combines the feedback and acceleration results at the same scale. OpenAI’s [diagonal proof](../verify/vendor/openai/OAI/NumberTheory/HeckeWeil/Flats/Diag/Close.lean) loads the plan into its own test, cancels the fast contribution and recovers an approximate rail identity at a reduced price.

These applications preserve OpenAI’s order of sufficiently large parameters. See [Scale.Large](../verify/vendor/openai/OAI/NumberTheory/HeckeWeil/Flats/Scale.lean) for the nested quantifiers on M, R₀, R and dS.

## The actual bounds

Write $R(x)=\prod_t w(x_t)$ for the product of worker values, and F for the common [SIMD machine](../verify/vendor/openai/OAI/NumberTheory/HeckeWeil/Flats/SpeedSpec.lean). In OpenAI’s scale notation Lean proves

$$
R(x)-F(x)=C(x)+2^{1000E}G(x)+L(x).
$$

| Part | Guarantee |
|---|---|
| C | An integral multiple of $2^{-Es^{300}}$ at each assignment, of absolute value at most $2^{Es^{400}}$ |
| Price of C | At most $2kE-\lfloor E/r^{100}\rfloor$ in bits, after fixing settings. Lean converts bits to natural logarithms when applying the exact price. |
| G | An integer, so the whole high term is divisible by $2^{1000E}$ |
| L | Absolute value at most $2^{-1000E}$ at every assignment |
| F | One controller with descriptor and code lengths bounded by $T^{100000}$, exponent magnitude bounded by $Es^{300}$ and local work and guess costs bounded by $\lfloor Es^{300}/H\rfloor$ per lane |

The underlying `Near` estimate has precision $r^5E$. Reducing it to $1000E$ leaves the same machine and correction.

**Scope.** OpenAI’s worker, rail normalization and scale parameters differ from the paper’s elementary factors and parameters. These bounds do not on their own give a compiler at the paper’s $e h^\epsilon$ size for every elementary factor. The proof also uses existence of some choices of local templates and packing parameters. The Zig implementations expose finite schedules, routes and certificate checks.

## Choose an executable entry point

| Goal | Interface |
|---|---|
| Search finite sequences by total RAM steps | [`factors.search.find`](chain.md#search-for-a-shorter-execution) |
| Build a route and recover all bit positions | [`restore.compile`](ports.md) |
| Combine products of weighted templates while accounting for cancellation | [`substitution.wide.evaluate`](substitution.md) |
| Find and verify an approximation with a separately priced correction | [`certified.search` and `certified.compare`](finite-acceleration.md) |
| Replay all weighted stages and check the two recovery equations | [`pipeline.runWide`](rail-replay.md) |
| Run balanced workers on the controller's own program | [`controller.execution.self`](feedback.md) |
| Run the finite self-description example | [`controller.run`](finite-acceleration.md) |

[Verification scope](verification.md) · [Documentation](README.md)
