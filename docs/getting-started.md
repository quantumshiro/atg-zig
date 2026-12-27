# Getting started with Zig

Install Zig 0.16.0. The demo and Zig tests use only the standard library.

## Run the demo and tests

Run commands from the project root.

| Goal | Command |
|---|---|
| Run all [JSON examples](cli.md) and quick checks | `zig build smoke` |
| Run the [digit worker](report-worker.md) | `zig build worker` |
| [Plan the controller](second-pass.md) before replay | `zig build cli -- plan examples/json/self.json` |
| Run the demo | `zig build demo` |
| Run the Zig tests | `zig build test --summary all` |
| Test with optimizations and safety checks | `zig build test -Doptimize=ReleaseSafe` |
| Check Zig outputs in Lean | `zig build verify --summary all` |
| Confirm that Lean rejects altered certificates | `zig build verify-negative` |

For the last two commands, [set up Lean and Mathlib](../verify/README.md) first. The negative tests change a rank, a circuit entry, a recovered matrix entry, a high-error exponent, a squared distance and a digit exponent.

If the global cache is read-only, run `export ZIG_GLOBAL_CACHE_DIR="$PWD/.zig-cache/global"` before building.

## Browse the API

Build a searchable reference directly from the Zig sources. Serve it locally so the browser can load the WebAssembly and source archive.

~~~sh
zig build api
python3 -m http.server 8000 --bind 127.0.0.1 --directory zig-out/docs
~~~

Open [the local reference](http://127.0.0.1:8000/) and search for `Target`, `accelerator` or `controller`. Stop the server with Ctrl+C.

## Use atg-zig in another project

The [example client](../examples/client) has its own build and dependency manifest. Run it directly from this checkout.

~~~sh
(cd examples/client && zig build run)
(cd examples/client && zig build self -Doptimize=ReleaseSafe)
~~~

The first command prints `weight=1.50 cut_rank=2 operations=28->4`. The [controller client](../examples/client/controller.zig) prints `settings=2 pins=16 assignments=12 identity_verified=true`.

To fetch the public repository, run the following command in a Zig project with a dependency manifest. Commit the generated URL and package hash to keep a reproducible version. Then proceed to step 2.

~~~sh
zig fetch --save=atg git+https://github.com/quantumshiro/atg-zig.git
~~~

For a local checkout, start with step 1.

1. Add `.atg = .{ .path = "../atg-zig" }` to `.dependencies` in your project’s `build.zig.zon`. Adjust the relative path to match your checkout.
2. In `build.zig`, register the module after defining the executable `exe`. Use the same `target` and `optimize` settings as your executable.

```zig
const dependency = b.dependency("atg", .{ .target = target, .optimize = optimize });
exe.root_module.addImport("atg", dependency.module("atg"));
```

3. Import the module in your Zig source with `const atg = @import("atg");` as shown below.

## First calculation

Share a binary index among the three vertices of an equilateral triangle with side length 1. Its planar width Δ is half the perimeter, or 1.5. The index carries one bit, so its weight is also 1.5.

```zig
const std = @import("std");
const atg = @import("atg");

test "one bit shared by three sites" {
    const a = std.testing.allocator;
    const t = atg.Target{ .sites = 3, .labels = &.{
        .{ .sites = &.{ 0, 1, 2 }, .dim = 2 },
    } };
    const points = [_]atg.Point{
        .{ 0, 0 }, .{ 1, 0 }, .{ 0.5, @sqrt(3.0) / 2.0 },
    };
    const prices = try t.prices(a, &points);
    try std.testing.expectApproxEqAbs(@as(f64, 1.5), prices.weight, 1e-12);
    var y = try t.dense(atg.Rational, a);
    defer y.deinit();
    try std.testing.expectEqual(try t.cutRank(&.{0}), try y.cutRank(a, &.{0}));
}
```

## Reading the results

Compute [shared-index weights](../src/shared.zig) and [matrix rank lower bounds](../src/rank_proof.zig) independently. See [src/root.zig](../src/root.zig) for the public modules.

**Storage and ownership**

- `Target` borrows the index sets and dimensions. You can compute weights and cut ranks without constructing a dense tensor. Call `dense` for the coefficients.
- `Tensor(K)` and `Matrix(K)` use zero-based, row-major indexing. The last site varies fastest. Within a site, labels run from most to least significant.
- Store owned results in `var` and release them with `defer result.deinit();`. Assignment makes a shallow copy. Use `clone` for independent storage where available. Free separately allocated slices with the caller’s allocator. Views borrow their backing storage.

**Precision and cost**

- Integers, `Rational`, `Dyadic` and `PrimeField(p)` are exact within their ranges. `Rational` uses a reduced signed 128-bit numerator and positive 128-bit denominator. Nonzero `Dyadic` values use an odd signed 128-bit mantissa and a 32-bit exponent. Intermediate values can trigger `error.Overflow`. Use a field for elimination that requires division.
- `f64` and `Complex` use floating point. Geometric quantities, logarithms and real lower bounds are approximate. Monte Carlo standard errors provide no rigorous error cap. Operations requiring absolute values do not apply to finite fields.
- Logarithms use base two except for Appendix B scores and `logBinomial`, which use natural logs. Dense tensors and exhaustive enumeration of subsets, bases, permutations or paths can consume substantial time and memory.

[Try circuit compression](compression.md)

[Documentation](README.md) · [Project overview](../README.md)
