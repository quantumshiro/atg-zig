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

- `.freeze` drops shared bits whose values are fixed by the nonzero rows at one endpoint. Both endpoints must have at most four input bits. It preserves all open pins, including the endpoints of earlier cuts.
- `.degree` and `.regroup` use the [value-preserving layout compiler](factor-lift.md). They carry earlier cut packets through later transformations, including padded bits.
- `.normalize` rebuilds a regular layout from occupied arcs. `.compact` first removes bases containing only unit factors. Both retain sites referenced by zero-width cuts.
- `.substitute` uses a supplied [motif catalog](motif.md) or generates routed identities for the occupied directions. Set `extend` to add unit sites when the graph has too few lanes for the slot map. The statistics charge the new positions explicitly.
- `readback` regenerates each setting and checks the serialized trees, addresses, exponent and cutoff. Both RAM images are checked against their terminal plans regardless of this flag.

Use `result.kept.contract` or `result.discarded.contract` to evaluate the separate sums. `replay` uses a shared work budget and checks that the two sums reconstruct the original weighted entry. In [a case with a nonzero correction](../tools/chain_cases.zig), the retained RAM gives $17/64$ on input zero and the discarded RAM gives $-1/64$. On input one the outputs are $-1/4$ and zero.

## Search for a shorter execution

Use `var plan = try f.search.find(a, input, .{});` and release the result with `defer plan.deinit();`. The returned `plan.output` supports the same `replay` and `contract` calls as a manually compiled schedule. `plan.indices` records the chosen indices in `Options.actions`.

The default menu contains `.freeze`, `.compact`, `.normalize` and degree restoration. The default budget covers all 20 nonempty schedules of length one or two over these actions. Substitution and regrouping need explicit parameters.

The [search](../src/factor_search.zig) compiles the empty schedule first, then tries nonempty schedules in order of length and action index. To include a substitution, pass `.actions = &.{ .compact, .{ .substitute = step } }` with the bounds from the example above. Set `depth` and `attempts` separately. A tie keeps the first plan. If the attempt limit interrupts enumeration, `complete` is false. The report counts candidates skipped for incompatible sizes or resource limits in `infeasible`. Invalid input and certificate failures can still return errors.

For each RAM, sum $2^k$ over alternatives with $k$ active bits in a menu. Multiply the menu totals and then multiply by the RAM clock length. Add these costs across exponents in **both** programs. This charges rejected assignments and gives the exact `contract` work for one output, excluding search, compilation, multiprecision arithmetic and replay against the original graph. `saved()` counts steps saved compared with the unmodified RAM. In [the six-candidate example](../tools/chain_cases.zig), removing idle bases changes the clock from 44 to 24 steps for each of two assignments, saving 40 of 88 steps.

[ChainSearch](../verify/AtgCheck/ChainSearch.lean) proves the tick count and minimality of the strict-improvement scan over a supplied list. Lean recomputes the choice for the six candidates and checks a separate example charging 2,725,888 retained and 680,960 discarded steps. The general proof assumes the menu widths and clocks accurately describe the compiled machines.

## Propagate a forced bit

In this example the first factor forces $x=1$. The second factor enforces $x=y$, so another round fixes $y=1$. The third factor compares $y$ with the external pin, giving $-1$ on input zero and $+1$ on input one.

```zig
test "let the planner find both restrictions" {
    const a = std.testing.allocator;
    var s = try f.source.compile(a, .{
        .bits = 3, .pins = &.{0}, .copies = 1, .shifts = &.{ 0, 0, 0 },
        .vertices = &.{
            .{ .ids = &.{1}, .data = &.{ 0, 1 } },
            .{ .ids = &.{ 1, 2 }, .data = &.{ 1, 0, 0, 1 } },
            .{ .ids = &.{ 0, 2 }, .data = &.{ 1, -1, -1, 1 } },
        },
    }, .{});
    defer s.deinit();
    const input = c.Input{ .layout = s.layout, .view = s.view };
    var plan = try f.search.find(a, input, .{});
    defer plan.deinit();
    try std.testing.expect(plan.complete);
    try std.testing.expectEqual(2, plan.output.stats.frozen_bits);
    try std.testing.expectEqual(128, plan.baseline);
    try std.testing.expectEqual(18, plan.cost.total());
    for ([_]u1{ 0, 1 }) |p| {
        var y = try plan.output.replay(a, input, &.{p}, 1 << 24);
        defer y.deinit();
        try std.testing.expectEqual(if (p == 0) @as(i8, -1) else 1, y.kept.value.signum());
    }
}
```

Each round reads every eligible table before changing any of them. A bit forced by conflicting endpoints has zero total contribution. In this case the compiler chooses the first endpoint's value and the second table becomes zero. It can remove part of a wire while keeping the free bits in their original order. `limits.freeze_work` bounds the sum of local evaluation charges for the whole schedule.

[Run.freeze](../verify/AtgCheck/ChainFreeze.lean) proves that if every fixed coordinate is forced by some factor and the reduced tables are the corresponding slices, the signed sum and absolute path mass agree. [The Zig tests](../src/factor_chain.zig) check all 81 pairs of unary factors with entries in $\{-1,0,1\}$, contradictory supports and partial wire removal.

### Check replicated graphs

Run the [seeded test](../tools/chain_sweep.zig) from the repository root with Zig 0.16.0.

```sh
zig test --dep atg -Mroot=tools/chain_sweep.zig -Matg=src/root.zig -OReleaseSafe
```

The test creates 64 graphs with two copies, separate sign tables and shifted wires. For each of the four pin assignments it compares the signed result, surviving paths and predicted work against execution. With seed 3319 the search reduced RAM steps on 62 graphs and retained the original plan on two. This sample measures a specific family of small graphs.

## Guarantees and costs

[Run.execute](../verify/AtgCheck/ChainExecution.lean) proves reconstruction by induction on finite compositions using the per-step placement and wiring certificates. With shared cuts it requires one level indexing and exponent across the cut assignments. [Bank.permute](../verify/AtgCheck/ChainBank.lean) lets each final bank change order without losing repeated settings or support. Path counts are computed separately for each output. The digit expansion can change the number of nonzero paths.

The caller supplies numerical bounds and caps and can specify a sequence or a finite set of actions. Generation is exhaustive and can increase traffic. Exceeding a cap returns an error. This identity alone gives no smallness bound on the discarded RAM and no asymptotic speedup. See [the size conditions](rounds.md) and [the exterior sum](task-sum.md) for those additional checks.
