# Exact tagged verification of a signed RAM

Section 11 uses the same address for all fields of a record. Each output names the input it reads. This direction matters for cycles longer than two. The implementation has three entry points.

| Operation | Interface |
|---|---|
| Sort binary records and keep a short-sort witness | [`tag_sort.Trace.issue`](../src/tag_sort.zig) |
| Verify a computation by instruction checks and sorted accesses | [`tag_ram.execute`](../src/tag_ram.zig) |
| Construct a trivalent network with nonswitchable calls | [`tag_cpu.Shape.hardware` and `tag_cpu.compile`](../src/tag_cpu.zig) |

## Make the circuit before choosing the code

The program below loads a one, applies its sign and accepts. The code and data bits are open pins. The three instructions require seven words including the input, so the circuit has 35 pins. The same hardware accepts the sample assignment returned by the compiler.

```zig
const atg = @import("atg");
const std = @import("std");

test "the fixed circuit scores the path" {
    const a = std.testing.allocator;
    const cpu = atg.tag_cpu;
    const shape = cpu.Shape{ .bits = 5, .code = 3, .data = 1, .capacity = 1, .steps = 3 };
    const tag = atg.routing.Tag{ .height = 4, .width = 5 };
    const cap = atg.tag_sort.net.Budget{ .gates = 50000, .wires = 120000, .incidences = 13000 };
    var fixed = try shape.hardware(a, tag, cap);
    defer fixed.deinit();

    const m = atg.ram.Machine{
        .bits = 5, .steps = 3, .capacity = 1, .input = &.{1},
        .code = &.{ .{ .op = .load }, .{ .op = .sign }, .{ .op = .accept } },
    };
    const guesses = [_]u128{ 0, 0, 0 };
    var witness = (try atg.tag_ram.execute(a, m, &guesses, tag, cap.incidences)).?;
    defer witness.deinit();
    const sign = try witness.check(a, m, &guesses, tag, cap.incidences);
    var run = try cpu.compile(a, m, &guesses, witness.trace, tag, cap);
    defer run.deinit();

    try std.testing.expectEqual(-1, sign);
    try std.testing.expectEqual(sign, try fixed.weight(a, run.path));
    const size = try cpu.Size.count(a, m, tag);
    try size.check(fixed);
    try std.testing.expectEqual(44132, size.gates);
}
```

`Shape.hardware` initializes a sample path for an all-zero program. It does not need a witness from the target program. `compile` takes an actual [machine trace](../src/ram.zig) and assigns its internal wires. `Net.weight` evaluates one complete assignment of the returned `stage.Block`. Each ordinary gate has at most three incidences. Copy trees allow a logical bit to feed several consumers, while each physical wire has at most two ends including pins and call ports.

## Why one path has one sign

- A program word contains an opcode and an indirection bit. The following word is the argument. All words are big endian. A guess is forced to zero outside a guess instruction, including after a halt.
- Data and code begin as writes to zero memory. A cycle has room for two instruction reads, a pointer read and one data access. The [word operations](../src/tag_word.zig) use ripple addition, subtraction modulo the word range and controlled shifts. Offsets at least the word width give zero.
- The compact software log uses consecutive times for active accesses. The circuit reserves four positions for each cycle. An absent access has a fixed flag and zero fields. Both formats order active accesses chronologically.
- The [column schedule](sorting.md) rearranges equal-size rows in fixed passes. Every short call gets the same source addresses for all fields. Each field uses $g$ low bits of a word with $w\ge g$. Extra bits are fixed to zero. Keys include the original row number, including for sentinels. Once the tags are guessed, verification reads them in order and compares adjacent keys without sorting the rows again.
- After sorting by address and time, the first read of a cell must be zero. A later read must agree with the preceding write. One regression test supplies a locally consistent stale read with a freshly sorted log. Both the software verifier and the physical circuit reject it.

## Size and proofs

For $b$-bit machine words let $L$ count instructions in the code, input words and time steps. Let $c$ bound both $b/g$ and the ratio of the padded height to $g$. For $b\ge5$, $w\ge g\ge4$ and integral $c\ge1$, [TagSize](../verify/AtgCheck/TagSize.lean) proves a bound on gates, tag incidences and pins of

$$6+5000(L+2^g)w c^9(1+\lceil\log_2 b\rceil).$$

The number of call layers is at most $4c^8$. For fixed $c$ and $w=g$ this gives the size estimate in (11.1) when $b,g=O(h)$. [TagCost](../verify/AtgCheck/TagCost.lean) spells out the individual charges. `Size.count` computes the same integer counts directly from the shape. Memory and incidence limits prevent oversized circuit construction.

[TagOrder](../verify/AtgCheck/TagOrder.lean) proves that each stable sort has one valid address assignment and padding preserves the relation. [TagMemory](../verify/AtgCheck/TagMemory.lean) proves the one-access RAM trace theorem for arbitrary finite word types, after the computation guesses have been fixed. [Generated checks](../tools/tag_ram_cases.zig) compare a real five-bit execution and the actual circuit sizes with Lean. The universal trace and cost theorems cover the mathematical model. The full Zig compiler has finite regression checks and has no source-level refinement proof yet.
