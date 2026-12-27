# From successive graph changes to signed RAM

Use [`atg.factors.chain.compile`](../src/factor_chain.zig) to carry a single graph block through any finite sequence of layout changes and six-point substitutions. Each substitution enumerates the histogram and digit choices on every active branch. The first time a term crosses either correction cutoff, the compiler sends it to a separate RAM program at its current exponent. All other terms enter the next step.

## A complete finite example

This example starts with two copies of a signed open bit. It restores the degree, removes idle bases and runs two substitutions. With the input $(1,0)$ the sign is negative. Both output programs own their images.

```zig
const std = @import("std");
const atg = @import("atg");
const f = atg.factors;
const c = f.chain;

test "keep the exponent through two substitutions" {
    const a = std.testing.allocator;
    var s = try f.source.compile(a, .{
        .bits = 1, .pins = &.{0}, .copies = 2, .shifts = &.{0},
        .vertices = &.{
            .{ .ids = &.{0}, .data = &.{ 1, -1 } },
            .{ .ids = &.{}, .data = &.{1} },
        },
    }, .{ .padding = .{ .minimum = 2 } });
    defer s.deinit();
    const input = c.Input{ .layout = s.layout, .view = s.view, .exponent = 27 };
    const step = c.Substitution{
        .extend = true,
        .bounds = .{ .m = 1, .j = try atg.Rational.init(63,32), .c = atg.Rational.int(300) },
        .reports = .{ .fields = 1 << 18, .high = 32, .low = 32, .population = 64,
            .levels = 64, .exponent = 1000 },
    };
    const ops = [_]c.Action{
        .{ .degree = .{} }, .compact, .{ .substitute = step }, .compact, .{ .substitute = step },
    };
    var result = try c.compile(a, input, &ops, .{ .readback = true });
    defer result.deinit();
    var y = try result.replay(a, input, &.{ 1, 0 }, 1 << 30);
    defer y.deinit();
    try std.testing.expectEqual(-1, y.kept.value.signum());
    try std.testing.expectEqual(27, y.kept.value.logFloor().?);
    try std.testing.expectEqual(0, y.discarded.paths);
}
```

## Choose the steps

- `.degree` and `.regroup` use the [value-preserving layout compiler](factor-lift.md). They carry earlier cut packets through later transformations, including padded bits.
- `.normalize` rebuilds a regular layout from occupied arcs. `.compact` first removes bases containing only unit factors. Both retain sites referenced by zero-width cuts.
- `.substitute` uses a supplied [motif catalog](motif.md) or generates routed identities for the occupied directions. Set `extend` to add unit sites when the graph has too few lanes for the slot map. The statistics charge the new positions explicitly.
- `readback` regenerates each setting and checks the serialized trees, addresses, exponent and cutoff. Both RAM images are checked against their terminal plans regardless of this flag.

Use `result.kept.contract` or `result.discarded.contract` to evaluate the separate sums. `replay` uses a shared work budget and checks that the two sums reconstruct the original weighted entry. In [a case with a nonzero correction](../tools/chain_cases.zig), the retained RAM gives $17/64$ on input zero and the discarded RAM gives $-1/64$. On input one the outputs are $-1/4$ and zero.

## Guarantees and costs

[Run.execute](../verify/AtgCheck/ChainExecution.lean) proves reconstruction by induction on finite compositions using the per-step placement and wiring certificates. With shared cuts it requires one level indexing and exponent across the cut assignments. [Bank.permute](../verify/AtgCheck/ChainBank.lean) lets each final bank change order without losing repeated settings or support. Path counts are computed separately for each output. The digit expansion can change the number of nonzero paths.

The caller chooses the sequence, numerical bounds and caps. Generation is exhaustive and can increase traffic. Exceeding a cap returns an error. This identity alone gives no smallness bound on the discarded RAM and no asymptotic speedup. See [the size conditions](rounds.md) and [the exterior sum](task-sum.md) for those additional checks.
