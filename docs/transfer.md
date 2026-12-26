# Arithmetic transfer across places

Section 16 asks whether a tensor close to a shared-index target at one embedding can admit cheaper approximations elsewhere. Zig builds and checks **finite decompositions**. Lean proves the **exclusion of sequences** under the growth, precision and certificate assumptions in the paper.

| Task | Zig entry point | Lean result under `AtgCheck.Transfer` |
|---|---|---|
| Certify rank for every complex assignment, Definition 16.1 | [`polynomial.CutCertificate(n).verify`](../src/polynomial.zig) | [`Certificate`](../verify/AtgCheck/S16Certificate.lean), [`Cut.universal`](../verify/AtgCheck/S16Minors.lean) |
| Shorten denominators, Lemma 16.2 | [`radix.Products(n).shorten`, `radix.Recovery`](../src/radix.zig) | [`Products.shorten`](../verify/AtgCheck/S16Shorten.lean), [`Growth.obstruction`](../verify/AtgCheck/S16Modular.lean) |
| Find a simultaneous local approximation, Lemma 16.3 | [`transfer.local.Problem(K).solve`](../src/local_cover.zig) | [`covering`](../verify/AtgCheck/S16Covering.lean) |
| Transfer at real and complex places, Theorems 16.4–5 | [`transfer.ArchTransfer(K).run`](../src/transfer_arch.zig) | [`Arch.plane`, `Arch.cut`](../verify/AtgCheck/S16ArchSpecialize.lean) |
| Recover polynomial coefficients, Lemma 16.6 | [`transfer.samples.Grid(K,n)`](../src/interpolation_grid.zig) | [`Interpolation.interpolation`](../verify/AtgCheck/S16Interpolation.lean) |
| Transfer at a finite prime, Theorem 16.7 and Corollary 16.8 | [`transfer.PrimeTransfer(K,n,m).run`](../src/transfer_prime.zig) | [`Chart.MonicChart.plane`, `Chart.MonicChart.cut`](../verify/AtgCheck/S16Theorem.lean) |
| Use a line instead of the plane, Corollary 16.9 | Both transfer routines, with the same arithmetic | [`LineLaw.exists_line`](../verify/AtgCheck/S16Line.lean), [`Arch.line`](../verify/AtgCheck/S16ArchSpecialize.lean), [`Chart.MonicChart.line`](../verify/AtgCheck/S16Theorem.lean) |

## A complete correction at the prime 2

Take $b^2=a$, $x=b/(1+a)$ and $F(x)=1+5x$. At $b=2$, $a=4$, the value of $F$ is 3. Clearing denominators in its square gives

$$
(1+a)^2 F(x)^2 = 1+27a+a^2+10b+10ab.
$$

The following scalar example runs the multiplier search, lifts the five monomial scalars and checks the trace. The resulting identity is $3^2=28-19+0$. The divisible term is $G=28$, the trace of the correction is $Z=-19$ and the residual is zero.

```zig
const std = @import("std");
const atg = @import("atg");

test "an exact transfer at two" {
    const alloc = std.testing.allocator;
    const Q = atg.Rational;
    const K = atg.NumberField(&.{0}); // ℚ presented as ℚ[X]/(X)
    const Pipeline = atg.transfer.PrimeTransfer(K, 1, 1);
    const order = K.Order.power;
    const unit = try atg.ideal.Lattice(K).fromOrder(order);
    const two = try atg.ideal.Place(K).init(order, try unit.scale(K.int(2)), 2);
    const pipeline = Pipeline{
        .chart = .{
            .degree = 2,
            .rhs = &.{.{ .exp = .{ 0, 1 }, .value = K.one }},
            .denominator = &.{
                .{ .exp = .{ 0, 0 }, .value = K.one },
                .{ .exp = .{ 0, 1 }, .value = K.one },
            },
            .numerator = .{&.{.{ .exp = .{ 1, 0 }, .value = K.one }}},
        },
        .multiplier = .{
            .order = order,
            .roots = .{.real(Q.zero, Q.zero)},
            .special = 0,
            .radius = try Q.init(1, 16),
            .q = 2,
        },
        .t = 2,
        .Qbits = 18,
    };

    var f = try atg.Family(K, 1).init(alloc, &.{});
    defer f.deinit();
    try f.addValues(.{0}, &.{K.one});
    try f.addValues(.{1}, &.{K.int(5)});
    const site = Pipeline.At{
        .family = f,
        .place = two,
        .point = .{ K.int(2), K.int(4) },
    };
    var x = try atg.Tensor(Q).fromSlice(alloc, &.{}, &.{Q.int(3)});
    defer x.deinit();
    var t = try atg.Tensor(K).fromSlice(alloc, &.{}, &.{K.int(3)});
    defer t.deinit();
    var result = try pipeline.run(alloc, x, t, &.{site}, 10);
    defer result.deinit();
    try pipeline.verify(alloc, x, t, &.{site}, result);
    try std.testing.expectEqual(Q.int(28), result.decomposition.g.data[0]);
    try std.testing.expectEqual(Q.int(-19), result.decomposition.z.data[0]);
    try std.testing.expectEqual(Q.zero, result.decomposition.l.data[0]);
}
```

The last argument of `run` limits candidates **per covering problem**. The input tensors and polynomial are borrowed. The result owns its corrections and decomposition. This small example checks the arithmetic. The asymptotic theorems also require target, price, size and accuracy hypotheses.

## Reading the witnesses

### Polynomial certificates and rounding

- **(16.1)–(16.2)** [`PlaneLaw.shared`](../verify/AtgCheck/S16PlaneLaw.lean) computes the charge of a product of shared labels. [`Laurent.Bound.log_sum`](../verify/AtgCheck/SoftSum.lean) bounds sums by the width-weighted log sum. The Lean definition of a certificate quantifies over every assignment. For a fixed cut, a minor of order $r+1$ has degree at most $(r+1)d$. The Zig verifier tests a rational grid of side $(r+1)d+1$ and verifies the claimed value at the Gaussian assignment. Set `max_points` to cap the grid size.
- **(16.3)** `radix.Products(n).shorten` rounds each complex multiplier and parameter to the nearest binary grid point, with ties to even. It takes the real part after multiplying the factors. The result owns the original Gaussian sum, its signed-digit Laurent polynomial and the dyadic truncation. `errorTensor` measures the exact error in the real part. `residual` checks divisibility and returns the new residual. `radix.Recovery.init` uses the actual exponent support. Its `verify` method tests each monomial identity.
- [`Growth.modular`](../verify/AtgCheck/S16Modular.lean) rules out a family of decompositions for every positive fixed power $B$. Its stronger threshold form chooses one $B_0$ after the common overhead and parameter growth bounds are fixed. [`Growth.Scale`](../verify/AtgCheck/S16Growth.lean) allows any sequence of natural scales tending to infinity.

### Covering and archimedean transfer

- **(16.4)** [`NumberField`](../src/number_field.zig) uses the low coefficients of a monic irreducible polynomial in increasing degree. Supply an integral basis of the maximal order. `Order.denominator` uses all entries together. The library checks closure of the order. Irreducibility and maximality are assumptions.
- [`transfer.Multiplier(K)`](../src/transfer_multiplier.zig) accepts one isolating disk per embedding. Include both conjugates. The special center is 1 at a real place and $1/2$ at each member of a complex pair. `arch` and `prime` construct the local balls. With $r=[K:\mathbb Q]$ and finite coset ideal $I$, `Problem.threshold` checks $\prod_\sigma R_\sigma \ge r^r |\operatorname{disc} K|\,N(I)$ in rational arithmetic. This sufficient condition is independent of the translated center.
- **(16.5)–(16.7)** [`transfer.Menu`](../src/transfer_menu.zig) takes $k=\lfloor g^2t\rfloor$ exactly for rational $g$. The two cutoffs apply independently to factors $Y-T$ and $T-V$. Use `iterator` for each signed product or `selectedPower` for the truncated polynomial computation. [`ArchTransfer`](../src/transfer_arch.zig) checks integrality before the trace and subtracts $Y^{\otimes t}-X^{\otimes t}$ in the congruence variant. Its `Bounds.require` takes ordinary radii for the special, selected and residual errors. The stored bounds are squared Frobenius bounds.
- `Problem.solve` enumerates the trace-dual coefficient box. `NoPoint` excludes every candidate. `UnresolvedEmbedding` means the isolating disks are too wide for a decision. `CandidateLimit` means the search budget ran out. The separate `Limits.init`, `Transfer.archimedean` and `ideal.search` routines use binary64 estimates.

### Monic charts and finite places

- **(16.8)–(16.9)** [`transfer.Chart(K,n,m)`](../src/transfer_chart.zig) takes $n$ base coordinates and $m$ original coordinates. Exponents and points use the order $[b,a_1,\dots,a_n]$. Set `rhs` to the right side of $b^d=R(a,b)$. The common denominator can depend only on $a$. `recovery` requires $d$ distinct sheet values at each selected base point. `Grid.indices` maps the chosen points back to their original positions. Pass **unpowered** samples in grid order to `verifySamples`.
- **(16.10)–(16.12)** `PrimeTransfer.run` checks the local precision of each polynomial approximation and uses `levelForBits` to round the selected local radii. `correction` clears denominators, reduces powers of $b$ and lifts only the scalar multipliers. The default lift radius is the least positive integer satisfying the covering threshold. Before taking the trace, the algorithm verifies $\xi U-\sum_v M_v\in 2^q\mathcal O_K$ entrywise. `expansion` combines the scalar lifts with the recovery weights to express $M_v$ as a sum of tensor powers. `Expansion.verify` checks that sum. The [tests](../src/transfer_prime.zig) also cover two split primes in $\mathbb Q(i)$.
- The Zig routine works with field-valued local representatives and finite candidate lists. Lean permits points in the completions. Its [monic model](../verify/AtgCheck/S16Model.lean) starts from polynomial families in the original coordinates, a fixed monic equation and a common denominator. The denominator must stay nonzero and the equation must remain separable on each closed polydisc. Lean derives [root bounds](../verify/AtgCheck/S16Roots.lean), [separation](../verify/AtgCheck/S16Separation.lean), coefficient growth and all-sheet interpolation on measurable subsets.

## Verification

Run `zig test src/transfer.zig` and `zig test src/radix.zig` for the finite algorithms. The [generated Lean cases](../tools/transfer_cases.zig) check concrete outputs, including the trace and coefficient identities above. [Mutation tests](../tools/transfer_mutations.py) alter signs, residues, weights and bounds and require failures at the expected lines.

The general proofs import the vendored OpenAI development. Start with `import AtgCheck.S16Theorem` and `open AtgCheck.Transfer`. The proofs establish mathematical statements and the generated checks verify individual outputs. Zig execution semantics remain outside these proofs. The exact executable types use bounded integers and report `Overflow` when an intermediate cannot be represented.
