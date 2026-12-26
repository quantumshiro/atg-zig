# Ternary levels after a substitution

Section 10 sums over local indices before passing tables to the next round. The new entries can be large signed integers. For a table $T$ use

$$
T=\sum_{d=0}^{n-1}2^d T_d,\qquad
T_d(v)=\operatorname{sgn}(T(v))\operatorname{bit}_d(|T(v)|).
$$

Every term uses **one level for the whole table**. A choice of levels $d_i$ over sites $i$ adds $\sum_i d_i$ to the outer exponent. The pins, internal wiring and order of table entries stay fixed.

## A two-site contraction

```zig
const std = @import("std");
const atg = @import("atg");
const p = atg.planes;
const Sum = atg.wide.Sum;

test "restore the integer contraction with signed ternary gates" {
    const a = std.testing.allocator;
    var values: [6]Sum = @splat(.{});
    defer for (&values) |*v| v.deinit(a);
    for (&values, [_]i64{ 3, -5, 0, 8, -2, 7 }) |*v, n| {
        v.* = try Sum.fromInt(a, n);
    }
    const sites = [_]p.Site{
        .{ .ids = &.{ 0, 1 }, .table = try p.Table.integer(values[0..4], 4) },
        .{ .ids = &.{1}, .table = try p.Table.integer(values[4..], 3) },
    };
    var choice = try p.select(a, &sites, &.{ 2, 1 });
    defer choice.deinit(a);
    try std.testing.expectEqual(3, choice.exponent);
    try std.testing.expectEqualSlices(i8, &.{ 0, -1, 0, 0 }, choice.gates[0].data[0..4]);

    var y = try p.contract(a, 2, &.{0}, &sites, .{
        .storage = .{ .digits = 20, .cells = 32 },
        .terms = 12,
        .operations = 4000,
    });
    defer y.deinit();
    for (y.data, [_]i64{ -41, 56 }) |v, n| {
        var expected = try Sum.fromInt(a, n);
        defer expected.deinit(a);
        try std.testing.expect(try v.eql(a, expected));
    }
}
```

`Table.integer` checks integrality and $|T(v)| < 2^n$ for every entry. `Table.init` also accepts dyadic fractions. Both borrow the input. Keep all entries and their sparse digits alive and unchanged for the lifetime of a view. `Product.init` copies the expansions and borrows the wiring. Use `materialize` to process one product of runs at a time.

## Long gaps

The digits of a [wide sum](wide.md) may have opposite signs. The last digit gives the overall sign. At any position there is a borrow exactly when the preceding nonzero digit has the opposite sign. The requested magnitude bit is the XOR of occupancy and borrow. After validation, `Table.at` uses a binary search.

```zig
test "read a bit of a trillion-bit integer" {
    const a = std.testing.allocator;
    const top = 1_000_000_000_000;
    var x = try Sum.fromAtom(a, .{ .m = -1, .exp = 0 });
    defer x.deinit(a);
    try x.add(a, .{ .m = 1, .exp = top }, false);
    const entries = [_]Sum{x};
    const table = try p.Table.integer(&entries, top);
    try std.testing.expectEqual(1, try table.at(0, 678_123_456_789));
    var runs = try p.Expansion.init(a, table, .{ .digits = 2, .cells = 2 });
    defer runs.deinit();
    try std.testing.expectEqual(2, runs.runs.len);
    try runs.verify(table, .{ .digits = 2, .cells = 2 });
}
```

All occupied positions give singleton intervals. In each remaining gap the entire ternary row stays constant. A retained interval $[a,b)$ has weight $2^b-2^a$. Zero rows are omitted. With $D$ occupied positions across the table there are at most $2D-1$ retained rows for $D>0$. This formula includes each endpoint even if another entry borrows through it.

The product of the retained counts can still be exponential in the number of sites. The budget separately caps input digits, retained cells, product terms and scalar operations. A scalar multiplication can involve many sparse digits. Intermediate exponents must fit `i64` for `wide.Sum` arithmetic. A single choice can carry an `i128` outer exponent.

## Proofs and checks

* [Signed normalization](../verify/AtgCheck/PlaneSign.lean) and [borrow propagation](../verify/AtgCheck/PlaneBorrow.lean) relate signed sparse digits to the ordinary magnitude bits.
* [Whole-table expansion](../verify/AtgCheck/PlaneNetwork.lean) proves the integer identity for arbitrary finite weighted sums of products.
* [Runs](../verify/AtgCheck/PlaneRuns.lean) proves exact reconstruction from disjoint singletons and empty gaps when all omitted digits vanish. [Grouped contraction](../verify/AtgCheck/PlaneGrouped.lean) applies it with arbitrary signed offsets to dyadic tables.
* [Generated cases](../tools/planes_cases.zig) check the examples above in Lean. The large gap uses a [symbolic theorem](../verify/AtgCheck/PlaneGap.lean). These proofs establish the mathematical identities. The allocation strategy, search code and choice of breakpoints in [planes.zig](../src/planes.zig) are covered by executable tests.
