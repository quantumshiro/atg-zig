# Multiprecision dyadic arithmetic

[wide.Sum](../src/wide.zig) stores an ordered list of signed binary digits. Each occupied exponent is an `i64`. A value such as $2^{10^{12}}+2^{-10^{12}}$ needs two digits. The storage cost grows with the number of occupied positions.

## Contract a network

```zig
const atg = @import("atg");
const std = @import("std");

test "cancellation after a product exceeding 128 bits" {
    const n = @as(i128, 1) << 126;
    const net = atg.Network(i128){
        .dims = &.{2},
        .outputs = &.{},
        .factors = &.{
            .{ .variables = &.{0}, .data = &.{ n + 1, n } },
            .{ .variables = &.{0}, .data = &.{ n - 1, -n } },
        },
    };
    var result = try net.contractWide(std.testing.allocator, 7);
    defer result.deinit();
    const value = try result.data[0].toDyadic();
    try std.testing.expect(value.eql(try atg.Dyadic.init(-1, 0)));
}
```

Here the two products are $(n+1)(n-1)$ and $-n^2$. Even though their sum is −1, the intermediate integers require more than 128 bits.

- `Network(K).contractWide` accepts integer, `Dyadic`, `wide.Atom` or `wide.Sum` inputs. The budget counts scalar operations in the same variable elimination plan used by `contractLimited`. The cost of a single multiplication depends on the number of digits.
- `Network(wide.Sum).enumerate` computes a reference answer by summing all assignments. Input values are borrowed. The output owns every digit.
- `program.Program.contractWide` counts signed or unsigned paths. `program.evaluateWide` checks the two discarded tails of a descriptor sum and charges the plans to a shared budget.
- [Compression and recovery](rail-replay.md) use wide path counts, signed stage products and common budgets. The compact APIs are still available.
- [modular.Witness.checkWide](../src/wide_witness.zig) checks the complete sum of restrictions at one tensor power. It returns both high and low error tensors. The maps and input tensors still use compact `Dyadic` entries.

## Use the scalar operations

Create a sum with `fromInt` or `fromAtom`. The latter takes a mantissa m and exponent e representing $m2^e$. The methods `add` and `append` modify the receiver. Use `clone` to keep an independent copy. Call `deinit(allocator)` once for each owned sum. A tensor’s `deinit()` releases all its entries.

| Goal | Methods |
|---|---|
| Exact arithmetic | `shifted`, `appendShifted`, `mul`, `pow`, `divExact` |
| Magnitude and denominator | `logFloor`, `valuation`, `height`, `small`, `divisible` |
| Reduce modulo a power of two | `centered`, `residue`, `nearZero` |
| Compact or export | `canonical`, `toDyadic`, `lean_export.sparseSum` |

`divExact` requires a dyadic quotient. Its work cap limits the steps of binary long division. In particular, dividing a very sparse input can still produce a dense quotient. `canonical` returns a non-adjacent signed representation. `toDyadic` reports overflow when the compact type cannot represent the result. For large exponents, use `lean_export.sparseSum` and the [verified binary checker](../verify/AtgCheck/Binary.lean). It reasons directly about occupied positions.

[Documentation](README.md) · [Dyadic comparison](comparison.md)
