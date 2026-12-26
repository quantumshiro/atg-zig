# From one accurate block to a modular comparison

Lemma 6.2 starts with two fixed integral tensors T and X on the same sites. At arbitrarily large powers n, an approximant A to $T^{\otimes n}$ is cheaper than $X^{\otimes n}$ at every ordinary spectral point. With sufficiently small absolute error this implies $T\preceq_M X$. With both errors the supply includes an extra shared label of size $2^{k_0}$. The maximum allowed denominator growth is $\limsup_n \log_2(2+h_n)/n \le k_0$.

The Zig API has two independent entry points. Use `Schedule` to estimate sizes without expanding a tensor. Use `Request` to test a particular block for which local maps are available.

## Plan a scale

```zig
const std = @import("std");
const atg = @import("atg");

test "pay for groups and exceptions" {
    const s = atg.lift.Schedule{
        .n = 128, .l = 8, .q = 5, .test_rate = 3, .selector_rate = 1,
        .errors = .{ .divisible = .{ .denominator = 500 } },
    };
    const budget = try s.budget();
    const batch = try budget.choose(.{ .copies = 2, .degree = 1 });
    try std.testing.expectEqual(192, budget.stride);
    try std.testing.expectEqual(737280, budget.precision);
    try std.testing.expectEqual(501, batch.plan.groups);
    try std.testing.expect(batch.selector_bits <= batch.allowed_bits);
}
```

Here q bounds both the binary log of the target format size and the log of the largest absolute integral entry per original copy, including the unscaled restriction rows. The selector allowance per copy is $k_0+1/l$. The method chooses a multiple of l large enough to absorb the polynomial part of the row count. The sufficient precision can be much higher than a given example needs.

## Construct the integral rows

In this example the target is (1,1). Both coordinates satisfy
$1=256+(-65279/256-1/256)$. The high part is divisible by 256 and the low part has magnitude exactly 1/256. A single scalar supply with local maps realizes the approximant. This example checks finite identities only.

```zig
const std = @import("std");
const atg = @import("atg");

test "generate all rows at three copies" {
    const a = std.testing.allocator;
    const Q = atg.Rational;
    const req = atg.lift.Request{
        .copies = 3, .format_bits = 1, .entry_bits = 0, .test_bits = 1,
        .exceptions = 1, .errors = .{ .divisible = .{ .denominator = 8 } },
    };
    const plan = try req.plan(8);
    const u = try Q.init(-65279, 256);
    var supply = try atg.Tensor(i64).fromSlice(a, &.{1,1}, &.{1});
    defer supply.deinit();
    var left = try atg.Matrix(Q).fromSlice(a, 2, 1, &.{u,u});
    defer left.deinit();
    var right = try atg.Matrix(Q).identity(a, 1);
    defer right.deinit();
    var maps = try atg.Maps(Q).init(a, &.{&.{left,right}});
    defer maps.deinit();
    var powers = try atg.lift.colors.Powers.init(a, supply, maps, 3, .{});
    defer powers.deinit();
    var rows = try atg.lift.bank.build(a, plan, powers, &.{1,1}, &.{u,u}, .{});
    defer rows.deinit();
    try std.testing.expectEqual(17, rows.rows);
    try std.testing.expectEqual(8, rows.cols);
}
```

- [Colors](../src/lift_colors.zig) replaces each distinct nonzero local coefficient by an indicator matrix and keeps its value as a scalar. `Powers.verify` checks every resulting span identity against the given approximant. Columns are ordered by copies, with the last copy varying fastest.
- [Bank](../src/lift_bank.zig) enumerates unordered partitions into groups with separate exceptional positions. Copies in a group may be interlaced with other groups. Identical rows from different partitions are retained. Use `bank.visit` to stream them. The visitor borrows a row for the duration of its call.
- [Plan](../src/lift.zig) checks one entry using `split` for rational data in an integer radix or `splitWide` for [sparse dyadics](wide.md). A negative low correction and a positive high correction may coexist. Absolute-only mode permits no high part.

The dense implementation uses checked i64 entries and the library's bounded rational type. Budget counts use checked u128 arithmetic. State, term, power and cell limits give explicit errors. A supplied dictionary still needs genuine restriction witnesses. A finite run cannot establish a spectral inequality on an unbounded sequence.

## Proof and assumptions

[The limit statements](../verify/AtgCheck/LiftSequence.lean) accept convergence along an arbitrary nonempty filter, use the extended-real limsup and impose no magnitude bound on the divisible error. [Lifting](../verify/AtgCheck/Lifting.lean) also discharges the exact upstream `TensorRate.Copy.Lifting` interface. It accepts the non-strict spectral comparison at all normalized prices and supplies the price inequality as well as the direct shared label.

1. [LiftKernel](../verify/AtgCheck/LiftKernel.lean) gets one sufficiently large batch of exact restrictions by scalar extension and comparison. The entries of the local maps come from a fixed finite alphabet. Products are determined by their multiplicities, so the number of distinct coefficients grows polynomially at fixed block size.
2. [LiftBank](../verify/AtgCheck/LiftBank.lean) builds a finite set of unscaled integral restrictions. For b positions, g groups and at most d exceptions, its size is bounded by $((C+1)(b+1)^a)^g 2^{pd}(2g+1)^b$, where a group of s positions has at most $C(s+1)^a 2^s$ rows and a block has at most $2^p$ entries.
3. [LiftSmall](../verify/AtgCheck/LiftSmall.lean) proves the absolute-error case over real and complex scalars. [LiftPeel](../verify/AtgCheck/LiftPeel.lean) handles both errors. It tests integral linear forms that vanish on the rows. Writing $T^n-P=Z=A+N$ keeps Z integral. In the expansion of $N^m=(Z-A)^m$, a group with j copies of A has at most hj digits of denominator. If $hj\le b$, multiplying by $D^b$ clears those denominators. Otherwise the proof processes the group and reduces the remaining count. Smallness then forces the integral test to vanish. This uses at most $h+1$ groups.
4. [LiftSelector](../verify/AtgCheck/LiftSelector.lean) converts short tests to signed digit planes and groups up to $2^{k_0nb}$ rows per plane. [LiftBudget](../verify/AtgCheck/LiftBudget.lean) bounds the remaining cost. [LiftScale](../verify/AtgCheck/LiftScale.lean) uses repetition and the [comparison equivalence](comparison.md) to obtain the full modular preorder.

`zig build verify` checks the universal statements and a generated example with all 17 rows. The example checks the decomposition, both error conditions, the precision threshold and a common annihilating vector. The negative suite changes one entry of the matrix and requires Lean to reject it.

[Documentation](README.md)
