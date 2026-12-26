# Halving a load in Section 10

A position carries the base cost $m$ and all incident internal field widths. The reference $X$ bounds the sum of these loads. Equation (10.5) also bounds the largest base mean and the root mean square by $DX/n$, where $n$ is the number of positions.

[`halving.zig`](../src/halving.zig) checks those three inequalities by integer products. `Reference.half` retains odd numerators exactly. `Moments.required` returns the smallest whole number bounding $n$ times both moments.

## Search a finite trace

The example starts with two bases and eight lanes. Two arcs of width one meet at each position, so the initial total is $16(1+2)=48$. Grouping four lanes at a time produces twelve positions including routing vertices. Only the second block prefix certifies halving at $X=64$. The new total is $2(1+4+4)=18$.

```zig
const std = @import("std");
const atg = @import("atg");
const h = atg.halving;

fn pair(comptime widths: []const usize) atg.energy.Layout {
    return .{ .bases = 2, .lanes = widths.len, .arcs = &.{
        .{ .from = 0, .to = 1, .shift = 0, .widths = widths },
        .{ .from = 1, .to = 0, .shift = 0, .widths = widths },
    } };
}

test "select a finite grouping and block prefix" {
    const a = std.testing.allocator;
    const steps = [_]h.Substep{.{
        .occurrences = &.{.{ .high = 1, .low = 1 }},
    }};
    const blocks = [_]h.Block{
        .{ .after = pair(&.{8}), .substitutions = &steps },
        .{ .after = pair(&.{4}), .substitutions = &steps },
    };
    const request = h.Search{
        .reference = 64, .high = 8, .m = 1,
        .rule = .{ .numerator = 1, .denominator = 4,
            .precision = 5, .substeps_log = 1 },
        .before = pair(&.{ 1, 1, 1, 1, 1, 1, 1, 1 }),
        .blocks = &blocks,
    };
    var f = try request.find(a);
    defer f.deinit();
    try f.verify(a, request);
    try std.testing.expectEqual(4, f.parameters.r);
    try std.testing.expectEqual(2, f.used);
    try std.testing.expectEqual(18, f.receipt.after.total);
    try std.testing.expectEqual(32, f.receipt.next.numerator);
}
```

The search tries dyadic grouping sizes in increasing order. Each trial chooses a common [affine placement](lanes.md), compiles and verifies the [repacking paths](repack.md), and checks prefixes of the supplied layouts and charges. A failed search returns `error.NoHalving`. Invalid inputs and resource limits have their own errors. A failed search says nothing about other block layouts.

The supplied blocks describe numerical data. Use [substitution checks](substitution.md) separately for the actual tensor identity and error decomposition. The sample numbers above illustrate the load argument.

## Two ways to verify a trace

* `measured` uses the observed squared energies, block coefficient and charge squares. For each substitution, the sum of high charges and the sum of low charges must each be at most $\lfloor2^{-p}X\rfloor$. The two charges at an occurrence are added before squaring. [HalfObserved](../verify/AtgCheck/HalfObserved.lean) proves the sufficient final inequality by summing the geometric recurrence. [HalfTrace](../verify/AtgCheck/HalfTrace.lean) reconstructs it from outgoing widths and pairs of charges. `writeLean` emits this record. See the [generated example](../tools/halving_cases.zig).
* `audit` checks a uniform schedule, including the regrouped moments, excess loads and total cost of corrections. `replay` also verifies the tree paths. [HalfCycle](../verify/AtgCheck/HalfCycle.lean) proves the induction step from (10.7), contributor lists, the per-block recurrence and the two budgets. [HalfAgain](../verify/AtgCheck/HalfAgain.lean) feeds (10.5) into the next placement through a lane bijection.

## Uniform parameters

Let $C=2^c$ bound the constants in (10.7), $A=2^g$ cover the [incidence and energy factors](dose.md), and $2^q$ bound the number of substitutions per round. The arguments of `Schedule.init(c,g,q)` have that order. [HalfSchedule](../verify/AtgCheck/HalfSchedule.lean) proves that the following choices suffice.

| Quantity | Value |
|---|---|
| Number of blocks | $r=c+3$ |
| Correction loss | $B=4A^2C^2$ |
| Moment factor | $D=2AC$ |
| Grouping factor | $R=512A^2BD^2$ |
| Budget per class, per substitution | $\delta X=X/(1024A^2B\,2^q)$ |

`structural(i,t)` supplies $c=18+4i+t$ for degrees at most $2^i,2^t$. [HalfBound](../verify/AtgCheck/HalfBound.lean) proves this envelope. `aggregate` uses measured contributor bounds. For an entire family, its inputs must bound all relevant instances independently of $D,R,\delta$.

`PortSchedule.init` accepts the [fixed-degree parameters](poincare.md) and two affine bounds for $g,q$. It computes the exponents symbolically. `Schedule.finite` reports `error.Overflow` if the lane count cannot fit a machine word. An admissible finite trace can still succeed under the observed criterion.

[Repacking](repack.md) · [Equation guide](coverage.md) · [Documentation](README.md)
