# Dyadic comparison and short tests

Definition 5.1 compares a target X with a supply Y on the same sites. At power n, add at most $2^{\varepsilon n}$ local restrictions of $Y^{\otimes n}$. Call the result P. Each entry must satisfy

$$X^{\otimes n} - P = G+L, \qquad G\in 2^{cn}\mathbb Z, \qquad |L|\le 2^{-cn}.$$

The denominator and magnitude of every local map entry are at most $2^{Hn}$. The constant H can depend on the two inputs and the accuracy and copy rates. The comparison requires a suitable construction at **all sufficiently large powers** for every positive accuracy rate c and every positive copy rate ε.

## Check a finite power

Use [modular.Witness](../src/modular.zig) with one list of local matrices per direct copy. Rows index target coordinates, columns index supply coordinates. Set `copy_bits` to the integer copy exponent and `height` to the allowed height at this power.

- `check` computes the residual modulo the upper lattice with bounded dyadics.
- `checkWide` returns two independent error tensors with [multiprecision coefficients](wide.md). It also reports the maximum map height and planned operation count. Call `deinit()` on its result.
- [comparison.Expansion.init](../src/comparison.zig) expands every supplied map into signed binary planes. Each row of the resulting matrix is a restriction of the supply. The expansion keeps the coefficients separate. Its term cap bounds the number of expanded rows.

## What a short test checks

For integral rows $w_i$ and an integral target g, a test at h bits asks whether every integral f with $|f_j|\le 2^h$ and $f\cdot w_i=0$ for all i also satisfies $f\cdot g=0$.

Let $2^p$ bound the number of entries, $2^q$ the magnitude of every row entry and $2^r$ the magnitude of every target entry.

| What you have | What follows | Zig |
|---|---|---|
| A two-error combination at precision $k\ge 2(p+h)+r+1$ | The short test at h bits passes | `Family.check`, `Bounds.guaranteed` |
| A test at $d+k$ bits with $d=3p+q+1+k$ | A combination exists at precision k with dyadic height at most d | `Bounds.transfer` |
| A proposed integer vector f | It refutes the supplied family exactly when it is short, kills all rows and pairs nontrivially with g | `Family.obstruction` |

The bounds are sufficient. For example, the Zig generator expands a map with entry $1+2^{-17}$ on the supply $(1,257)$. The target is $(1,1)$. At precision 8 the second residual has both a high part of −256 and a low part of $-257/2^{17}$. Lean proves that every test vector bounded by 4 passes. It also checks the counterexample $(257,-1)$ at 9 bits. That counterexample rules out the test for this particular family.

## Repeat a block

[repetition.Block](../src/repetition.zig) checks the two-error expansion once. Its `plan` uses only integer bit counts. A plan for b copies certifies a short test on the repeated target with a dictionary of products. Each slot contains an integral row or a coordinate vector. At most $\lfloor b/t\rfloor$ slots may use coordinates.

```zig
const std = @import("std");
const atg = @import("atg");

test "a repeated dictionary with both errors" {
    const a = std.testing.allocator;
    var rows = try atg.Matrix(i64).fromSlice(a, 3, 2, &.{ 1, -1, 1, -1, 1, -1 });
    defer rows.deinit();
    const factors = [_]atg.wide.Atom{
        .{ .m = 1, .exp = 0 },
        .{ .m = 1, .exp = -240 },
        .{ .m = 1, .exp = 240 },
    };
    const block = try atg.repetition.Block.init(a, .{
        .rows = rows, .target = &.{ 1, -1 },
    }, &factors, 240);
    const plan = try block.plan(5, 0, 0);
    try std.testing.expectEqual(30, plan.test_bits);
    try std.testing.expectEqual(25, plan.selector_bits);
    var storage: [5]usize = undefined;
    var it = try plan.words(&storage);
    var count: usize = 0;
    while (it.next()) |_| count += 1;
    try std.testing.expectEqual(2133, count);
}
```

Pass `plan(copies, t, required_bits)` a positive copy count, a denominator t (zero selects the largest certified value) and a minimum number of test bits per block. For $h\ge 2q+2$ and $k\ge 20ht$, the test covers $hb$ bits. Here $2^q$ bounds the number of rows, the number of coordinates, the absolute target entries and the absolute row entries after multiplication by the integer mantissas. If $2^a$ bounds the number of rows and $2^{at}$ bounds the dimension, the dictionary needs at most $(2a+1)b$ selector bits. These are sufficient conditions. `InsufficientPrecision` does not refute the comparison.

The block borrows all input slices. The iterator reuses its storage and yields indices of rows followed by indices of coordinate vectors. `plan.entry` evaluates one coordinate exactly. `block.split` computes the integral layers at one coordinate and `recover` reconstructs the target entry. Release both returned objects with their respective `deinit` methods. The sparse word count concerns products before deduplication. Applying the dictionary to an actual supply also requires that each row be a restriction and that the supply be nonzero to generate coordinate vectors.

## Formal comparison

[Comparison.lean](../verify/AtgCheck/Comparison.lean) proves both estimates, identifies the short-test clause over the rationals with OpenAI’s `Tests` and proves `uniform_iff` for families with exponential dimension and linear bit bounds. The transfer uses OpenAI’s lattice lemmas. It is an existence proof.

[PaperMaps.lean](../verify/AtgCheck/PaperMaps.lean) defines the local maps, height, power witnesses and quantifiers above. [Palette.lean](../verify/AtgCheck/Palette.lean) shows how to replace a word over a finite alphabet with a polynomial number of signed local restrictions. [OrderToPaper.lean](../verify/AtgCheck/OrderToPaper.lean) proves that OpenAI’s singleton `AsymptoticOrder` implies the comparison in Definition 5.1 for a dyadic supply. The proof also permits arbitrary rational targets.

[PaperToOrder.lean](../verify/AtgCheck/PaperToOrder.lean) proves the reverse implication and combines both directions in `AtgCheck.Paper.compare_iff`. It covers arbitrary finite nonempty sets of sites, including the paper’s case of two or more. The supply has a fixed dyadic height bound and the target may have arbitrary rational entries. Zero tensors are included. [DirectCopies.lean](../verify/AtgCheck/DirectCopies.lean) proves the same equivalence for the upstream relation `BelowMod` with explicit shared copy tags. It also proves that the height condition is exactly a reduced denominator $2^j$ with $j\le h$ and absolute value at most $2^h$.

### Why a fixed alphabet suffices

1. [SignedMaps](../verify/AtgCheck/SignedMaps.lean) expands a height-H map into at most $(2H+1)^{|S|}$ signed restrictions. Their entries are bounded independently of the scalar exponents. [Expansion](../verify/AtgCheck/Expansion.lean) groups arbitrary powers. [Push](../verify/AtgCheck/Push.lean) handles spectators, site maps and rational postcomposition with a common denominator.
2. [DigitLayers](../verify/AtgCheck/DigitLayers.lean) groups all negative exponents with the small error into a single integral layer. Exponents above the precision join the divisible part. After division by $2^k$ its magnitude has a bound independent of the largest exponent.
3. [Repeat](../verify/AtgCheck/Repeat.lean) expands products of those integral layers. Large total exponents already guarantee divisibility. For the other terms, opening the layers gives either enough small factors or only a few exceptional slots.
4. [Sparse](../verify/AtgCheck/Sparse.lean) proves a count for words of restrictions with exceptional slots replaced by coordinate vectors. [BlockTicket](../verify/AtgCheck/BlockTicket.lean) makes the finite alphabet explicit and applies OpenAI’s `rate_multiples` to cover every sufficiently large power.

This proof gives an equivalence of mathematical relations. It does not turn one finite witness into a decision procedure for the asymptotic order.

[Documentation](README.md) · [Run Lean](../verify/README.md)
