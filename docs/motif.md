# Six-point maps and their values

[`atg.motif`](../src/motif.zig) builds the six local factors for Section 10.2. A [checked book](../src/motif_book.zig) pairs a [width menu](shrink-reports.md) with ternary maps in the order A, B, C, D, M, N. Every row must recover the product of the AB and CD equality tensors. All exponents are binary.

## Recover one entry

A single AB bit requires two copies at scale one because its squared demand norm is three. Each copy below can use either of two equally weighted terms. Even identical terms have separate selector codes.

```zig
const std = @import("std");
const atg = @import("atg");
const m = atg.motif;

test "three histograms and four ordered choices" {
    const a = std.testing.allocator;
    var term = m.routed(.{ 1, 0 }, .m);
    term.exponent = -1;
    var book = try m.Book.init(a, 1, 1, &.{.{
        .direction = .{ 1, 0 },
        .terms = &.{ term, term },
    }}, .{});
    defer book.deinit();

    const bits = m.Ends{ .a = &.{1}, .b = &.{1}, .c = &.{}, .d = &.{} };
    var result = try m.replay(a, book, bits, .{});
    defer result.deinit();
    try std.testing.expectEqual(3, result.profiles);
    try std.testing.expectEqual(4, result.orders);
    try std.testing.expectEqual(64, result.assignments);
    try std.testing.expectEqual(4, result.surviving);
    try std.testing.expectEqual(0, result.full.logFloor().?);
    try std.testing.expectEqual(0, result.discarded.signum());

    const actual = try bits.actual();
    const profile = try m.Profile.find(a, book, actual);
    var pair = try profile.at(a, book, actual, 1, .{});
    defer pair.deinit();
    var site = try pair.compile(a, 0, .{});
    defer site.deinit();
    try std.testing.expectEqual(2, pair.orders.len);
    try std.testing.expectEqual(11, site.prepared.inputs);
}
```

There are two AC and two BC payload bits per assignment. Each of the four orders has one surviving assignment of weight $2^{-2}$. The selector on each supply edge is four bits. A sees one original bit, two selector words and two AC bits. The second requested AB bit is pinned to zero.

## Supply a book

Use one of the following entry points.

| Input | Call | What is checked |
|---|---|---|
| A packed [`shrink.Input`](shrink.md) | `automatic` | Collects the distinct rounded directions and routes AB through C and CD through M or N. |
| A signed restriction or path certificate for every term | `Book.init` | Checks dimensions, signs, codes and equality of the weighted sum to both wires. |
| Candidate maps and a precision window | [`search.solve`](../src/motif_search.zig) | Builds the supply tensors from widths, solves for dyadic terms, emits both corrections, then checks the resulting book independently. |

`m` must be a positive multiple of the denominator. Definitions are sorted strictly by direction. The template demand widths are the direction components multiplied by `m / denominator`. Every supply field follows the edge order AC, AM, CM, DN, BC, BN, CN, DM. Dense maps are row-major. Rows index the demand leg at a site. Columns concatenate that site's incident fields in edge order, most significant bit first. M and N have one row. A correction has no supply payload and one signed nonzero entry per site.

A [route certificate](templates.md) is a single word containing one alternative with exactly the stated edges. The checker follows every path, rejects reused edges and forces unused bits to zero. Its local maps consist of equality and pinning tests. It can check thousands of bits without allocating the dense tensor. The two built-in paths provide an exact fallback. Their widths can fail the independent [energy and load bounds](halving.md). A successful linear solve also says nothing by itself about which supply products are cheap.

## Select a histogram and evaluate its maps

1. `Profile.find` computes the rounded direction and number of copies. `rank` and `unrank` index all count vectors. Zero demand has one empty setting.
2. `Occurrence.init` accepts one count vector. `Profile.at` constructs the same object by index. Both borrow the book. Use `shape` to locate the original demand bits, each selector and its payload.
3. `compile` returns an owned [dictionary recipe](tasks.md). The local code checks every incident selector and its histogram. It splits payloads at the selected boundaries and appends zero bits at the end of the demand. A selector can be fixed locally only when the order is unique.
4. `contract` runs the six recipes on every valid order and payload. `replay` includes every histogram and checks the complete weighted sum against the original entry. It separately records the terms kept and discarded by the two weighted correction limits. The limit on work charges recipe evaluation, including input copies. Building recipes uses separate storage and order budgets.

[Generated Lean cases](../tools/motif_cases.zig) test a map with image $[[3,0],[16,3]]$. The solver rounds $1/3$ to $3/8$. The diagonal terms need a low correction of $-1/8$. The lower off-diagonal term needs a high correction of $-6$. The tests compare all four original entries, the retained sums and the omitted sums.

## General proofs

[MotifIndex](../verify/AtgCheck/MotifIndex.lean) proves the masked sum with spare indices. [MotifPorts](../verify/AtgCheck/MotifPorts.lean) reduces eight independently summed selector words to one common ordering. [MotifPayload](../verify/AtgCheck/MotifPayload.lean) gives the exact offset of each bit in each payload. [MotifProducts](../verify/AtgCheck/MotifProducts.lean) proves the fiber sum and the common scalar. [MotifPin](../verify/AtgCheck/MotifPin.lean) recovers both original wires from the single-template identities. The proof holds at any finite width. The Zig checker uses explicit limits. Precision after an exterior contraction also depends on the [global cutoffs](task-sum.md).
