# Wire substitutions and products

The input of Lemma 5.10 is a demand X and a finite menu of supplies. The hypothesis compares X with the largest supply **at each modular point**. The maximizing supply may depend on that point. The conclusion allows the ordinary terms to choose different products of supplies.

## Find a product of binary wires

Each pair in a bundle is an equality wire with a single bit. In this example the demand uses both links in a chain. Each alternative supplies just one link twice. Neither works alone. Choosing one of each realizes two copies of the demand.

```zig
const atg = @import("atg");
const std = @import("std");

test "two alternatives supply two copies" {
    const a = std.testing.allocator;
    const routes = atg.wire_plan;
    const spec = routes.Problem{
        .sites = 3,
        .demand = &.{ .{ 0, 1 }, .{ 1, 2 } },
        .alternatives = &.{
            &.{ .{ 1, 0 }, .{ 0, 1 } },
            &.{ .{ 2, 1 }, .{ 2, 1 } },
        },
    };
    try std.testing.expectError(error.NoDisjointRouting, routes.find(a, spec, 1, .{}));
    var plan = try routes.find(a, spec, 2, .{});
    defer plan.deinit();
    try plan.verify(a, spec);
    var dense = try plan.dense(a, spec, 1000);
    defer dense.deinit();
    try dense.verify(a);
}
```

[`wire_plan.find`](../src/wire_plan.zig) searches multisets of alternatives at a fixed power. It backtracks across paths, allowing repeated sites and requiring distinct supply edges. A failed search rules out only this routing method at the chosen power. State and size limits return separate errors. The symbolic plan can be checked even if the dense tensor is too large to build. For small examples, `dense.row()` gives a row for the solver below.

`wire_plan.emitLean(allocator, writer, spec, plan, serial)` emits declarations for a file importing `AtgCheck.WirePlan`. Use a different serial number for each plan. [WirePlan](../verify/AtgCheck/WirePlan.lean) proves that any accepted path list gives an exact restriction over every field and hence the menu inequality at every ordinary point. The kernel checks edge multiplicities, path endpoints and unused edges. This certificate concerns ordinary restriction. Lemma 5.10 below has a modular hypothesis.

## Construct a finite template

Use [`template.search.solve`](../src/template_search.zig) with a demand, signed restrictions and an explicit precision budget. Each `Row` borrows its source tensor and one signed local matrix per site. Rows may have different source dimensions. The supplied product width is checked against the allowed total. The caller supplies the correspondence between each source tensor and the product it represents.

```zig
const atg = @import("atg");
const std = @import("std");

test "a non-pivot coordinate needs both corrections" {
    const a = std.testing.allocator;
    const S = atg.template.search;
    var demand = try atg.Tensor(i64).fromSlice(a, &.{2,1}, &.{1,0});
    defer demand.deinit();
    const wire = atg.Target{ .sites = 2, .labels = &.{.{
        .sites = &.{0,1}, .dim = 32,
    }} };
    var x = try wire.dense(i64, a);
    defer x.deinit();
    var left = try atg.Matrix(i64).init(a, 2, 32);
    defer left.deinit();
    var right = try atg.Matrix(i64).init(a, 1, 32);
    defer right.deinit();
    @memset(left.row(0)[0..3], 1);
    @memset(left.row(1)[0..24], 1);
    @memset(right.data, 1);
    const rows = [_]S.Row{.{ .source = x, .width = 1, .local = &.{left,right} }};
    const b = atg.template.Budget{
        .width = 3, .low = 1, .high = 1, .extra = 2, .selector_bits = 3,
    };
    var p = try S.solve(a, demand, &rows, b, .{});
    defer p.deinit();
    try p.verify(a, demand, &rows, b);
    try std.testing.expectEqual(1, p.high.len);
    try std.testing.expectEqual(2, p.low.len);
}
```

The sole row is (3, 24). Solving for the first coordinate gives 1/3. Rounding to 9 fractional bits gives 171/512. The generated Lean example checks the signed digits and the two output identities.

| Coordinate | Demand | Ordinary Z | High G | Low L |
|---|---:|---:|---:|---:|
| 0 | 1 | 513/512 | 0 | −1/512 |
| 1 | 0 | 513/64 | −8 | −1/64 |

The pivot solve uses checked rational arithmetic. The signed terms and corrections use [sparse dyadics](wide.md). The two resource limits count fractional division steps and emitted digits. Failure to find a witness for the chosen rows and minor does not decide the spectral hypothesis. If the local dyadic maps are already known, [`template.compile`](../src/template.zig) can split them directly.

## Compose substitutions

1. Obtain a matrix with `search.evaluateRows` and call `Proof.at` to reconstruct one `Entry` for a chosen output coordinate. Release the matrix with `deinit()` and each entry with `deinit(a)`.
2. Supply each entry, width and target value in a `template.batch.Factor`. Use `Cut.ratio(B, numerator, denominator)` for the same rational cutoff on each tail, or specify two integer cutoffs independently.
3. Call [`template.batch.truncate`](../src/template_batch.zig). It checks every factor, records only reachable pairs of widths and verifies the product identity and both bounds. Release the product with `deinit(a)`.

For total width at most B and cutoffs a and b, the discarded low part has magnitude at most $2^{2B-c_L(a+1)}$. The high part is an integer multiple of $2^{c_H(b+1)-(c_L+M)B}$. Discarding a low term takes priority. The sum over the other high choices is $Z+G=X-L$ at each unaffected factor. Bounding G separately there would invalidate the low estimate.

## General Lean proofs

- [Alternatives](../verify/AtgCheck/Alternatives.lean) deduces the short tests from modular spectral domination. Each row retains a representation by local signed maps on a product of supplies.
- [TemplateWindow](../verify/AtgCheck/TemplateWindow.lean) applies the lattice transfer theorem at the sum of the denominator and high precisions. The highest digit is moved into G. Both corrections are expanded into signed coordinate vectors.
- [WireTemplates](../verify/AtgCheck/WireTemplates.lean) proves the result for every sufficiently large width m. If one demand has at most $2^p$ entries and each alternative at most $2^q$, `template.margin(p,q)` gives $M=3p+q+6$. This sufficient bound works for all accuracy rates. A particular certificate can use a smaller M, as in the example.
- [TemplateProduct](../verify/AtgCheck/TemplateProduct.lean) proves the integer cutoffs and the real-exponent statement of Corollary 5.11. The bound includes the ceiling in the divisibility exponent.

[Comparison](comparison.md) · [Documentation](README.md)
