# Iterating a compression step

Section 14 eliminates tagged permutation calls in decreasing order of height. A pass can change the tensor. Its witness separates the difference into a cheap correction $C$, a divisible error $G$ and a small error $L$. The library checks each pass and sums the differences on the **original rails**.

Import `atg.descent`. Use [`machine.execute`](../src/stage_descent_machine.zig) for trivalent stages, [`run.iterate`](../src/stage_descent_run.zig) for precomputed tensor slices, or [`change.evaluate`](../src/stage_descent_change.zig) for one height. Their reports own their storage. The caller retains the inputs.

## A signed substitution

Take the two-pin table $P=(1,0,0,0)$. The source has value $P$. Its replacement has two terms $2P$ and $-P$. Discarding the first leaves $-P$ on the output, and records $C=2P$ in the certificate. A single rectangle covers $C$.

```zig
const std = @import("std");
const atg = @import("atg");
const D = atg.descent;

test "a descent with a nonzero correction" {
    const a = std.testing.allocator;
    const hw = atg.stage.Stage{
        .factors = 2,
        .pins_per_factor = 1,
        .block = .{ .hardware = .{
            .bits = 1,
            .pins = &.{0},
            .gates = &.{.pin(0, 0)},
        } },
    };
    const source = D.machine.Concrete{
        .hardware = hw,
        .descriptors = &.{.{ .order = &.{ 0, 1 }, .settings = &.{}, .exponent = 0 }},
    };
    const target = D.machine.Concrete{
        .hardware = hw,
        .descriptors = &.{.{
            .order = &.{ 1, 0 },
            .settings = &.{},
            .exponent = 0,
            .negative = true,
        }},
    };
    const old = [_]D.change.Descriptor{.{
        .old = &.{ 1, 0, 0, 0 },
        .exponent = 0,
        .settings = &.{
            .{ .increment = 1, .discard = true, .output = .{ .small = &.{ 1, 0, 0, 0 } } },
            .{ .increment = 0, .discard = false, .output = .{ .small = &.{ -1, 0, 0, 0 } } },
        },
    }};
    const pass = D.machine.Pass{
        .target = target,
        .descent = .{
            .p = .{ .rails = 1, .path_rate = 2, .precision = 5003, .shift_rate = 1, .descriptor_bits = 2 },
            .initial_budget = 1,
            .layers = &.{.{ .volume = 1, .descriptors = &old }},
        },
    };
    const limits = D.machine.Limits{ .rails = 1, .replicas = 2 };
    var out = try D.machine.execute(a, source, &.{pass}, limits);
    defer out.deinit();
    try out.verify(a, source, &.{pass}, limits);
    try std.testing.expectEqual(-1, out.acceleration.target[0].signum());
    try std.testing.expectEqual(1, out.acceleration.diff.correction[0].valuation().?);
    try std.testing.expectEqual(2, out.price.cost.margin);
    try std.testing.expect(out.controls[0]);
}
```

The example checks a single finite substitution. It omits the optional large-scale size and volume tests. The final switch swaps the factors, and changing its bit invalidates `out.verify` even though $P$ itself is symmetric.

## Schedule and accounting

Let $h=2^n$, $D=Yh^{-a}+e$ and $t=2^{-w}$. A **height** eliminates the calls at $g_i$. A **pass** eliminates the whole schedule, including small exact calls. Multiple passes apply the recurrence for $Y$.

| Operation | Executable check | Lean development |
|---|---|---|
| Choose $g_0=h-(A+10)n$, then $g_{i+1}=\lfloor tg_i\rfloor-b_0$ until $g_J<n^2$ | [`clock.Parameters.paper` and `clock.Schedule.init`](../src/stage_descent_schedule.zig) | [Schedule and first delay](../verify/AtgCheck/StageDescentSchedule.lean), [asymptotic bounds](../verify/AtgCheck/StageDescentHeights.lean) |
| Find $W_0=\lceil Dh^{2\kappa}\rceil$ and $Y'=\lfloor Dh^{4\kappa}\rfloor$ | [`rates.Rates.step` and `plan`](../src/stage_descent_rate.zig) | [Recurrence](../verify/AtgCheck/StageDescentRecurrence.lean), [hardware size](../verify/AtgCheck/StageDescentSize.lean) |
| Assign blocks in decreasing enabled order and compact their complete records | [`distribution.Hardware.assign` and `Plan.route`](../src/stage_descent_cells.zig) | [Cyclic assignment](../verify/AtgCheck/StageDescentDeal.lean), [cell capacity](../verify/AtgCheck/StageDescentReserve.lean) |
| Charge first and delayed children at their due heights | [`ledger.track`](../src/stage_descent_ledger.zig) | [Physical and enabled volumes](../verify/AtgCheck/StageDescentVolume.lean) |
| Splice catalyst identities into the original rails | [`splice.Plan.init` and `price`](../src/stage_descent_splice.zig) | [Length rebate](../verify/AtgCheck/StageDescentSplice.lean), [price bound](../verify/AtgCheck/StageDescentPrices.lean) |
| Eliminate short calls and permute factor bundles on one fabric | [`lanes.Fabric.configurations` and `apply`](../src/stage_descent_lanes.zig) | [Exact calls](../verify/AtgCheck/StageDescentExact.lean), [Beneš network](../verify/AtgCheck/StageDescentBenes.lean), [replicas](../verify/AtgCheck/StageDescentSIMD.lean) |

- `clock.Power.init(p, q)` represents $p/q$. `apply` takes integer roots using multiprecision integers. The delay is the **first** later height no larger than $g_i^{1-d}$. A null `due` sends the verification directly to an exact call. The factored volumes support heights whose powers of two do not fit in a word.
- `Rates.plan` starts at $eh^A$, uses at most $\lfloor A/(a-4\kappa)\rfloor+1$ passes and stops at $eh^{\epsilon/2}$. It uses outward rounding with 320 fractional bits. `InconclusiveRounding` means that the endpoints give different integer bounds. `InsufficientScale` means this input fails the finite decay test.
- Set `Pass.accounting` to check $W_i=2^{13i}W_0$, $W_i\le U_i\le 2W_i$, block mergers, assignments and the final exact cutoff against the supplied production records. Set `Limits.dynamics` to enforce the number of passes, initial budgets, individual size bounds and final size with selectors. The `operations` limit bounds table visits and contractions. It excludes work such as fitting the rectangle cover.

## Precision and price

A descriptor's `old` array lists signed cut paths with the exterior coordinate varying fastest. Its entries lie in $\{-1,0,1\}$. A replacement setting has an integral table of the same shape, a binary shift and a discard flag. Choose `.small` for `i128` or `.wide` for [sparse sums](wide.md).

[`change.evaluate`](../src/stage_descent_change.zig) checks the path count and removes terms outside $[-2048E-(C_1+2)W_i,2048E)$. At each retained path it compares the old entry with **all** replacement settings at precision $cU_i$, with $c>C_1+5000$. It collects terms by descriptor and setting before splitting retained and discarded tensors. Duplicate labels contribute with multiplicity. [`run.descend`](../src/stage_descent_run.zig) checks the initial error and adjacent interfaces, then enforces $1800E$ precision. `iterate` checks $1000E$ on the final difference.

[`cost.price`](../src/stage_descent_cost.zig) replays every dyadic coefficient on each nonrail slice. A peak of $r$ rectangles costs at most $(4k-2)\lceil\log_2 r\rceil$ on $k$ axes, with cost zero for $r\le 1$. `machine.execute` requires a **strict** margin below $2E$ for the accumulated correction. `NoStrictSaving` means that this sufficient certificate failed. Other factorizations or a geometric argument may give a better bound.

## What Lean proves

[`Series.Config.descent`](../verify/AtgCheck/StageDescentMachine.lean) proves Lemma 14.1 from a per-stage construction `Builds`. It uses [a signed layer comparison](../verify/AtgCheck/StageDescentLayer.lean) and [the telescope](../verify/AtgCheck/StageDescentChain.lean). [`Series.Config.accelerate`](../verify/AtgCheck/StageDescent.lean) iterates this result, pays for the switches and obtains one stage of size at most $eh^\epsilon$. For every fixed nonrail assignment it supplies $X-Y=C+G+L$, a strict spectral saving for $C$, a common denominator, $2^{1000E}$ divisibility for $G$ and $|L|\le 2^{-1000E}$.

[The common schedule](pipeline.md#accounting-across-heights) derives `Builds` from a `Factory` with a single state sequence for all nonrail inputs. `Protocol.descend` turns the tagged step and its physical restrictions into the wiring bound.

The local construction includes the earlier compression, replacement tables, discarded wiring and hardware bounds. Zig accepts these data and independently contracts both trivalent stages. The theorem applies when the local hypotheses hold. Neither claim supplies a fast replacement for every arbitrary input. See [the controller](feedback.md) for how the saving enters the diagonal argument.
