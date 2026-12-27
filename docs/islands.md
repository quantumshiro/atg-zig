# One compression step

[`atg.islands`](../src/islands.zig) implements the cutoffs, transfer costs and cyclic assignment in Section 11. The input is a family of [task plans](tasks.md) for the compressed graph blocks. Use [`atg.island_ram`](../src/island_ram.zig) for the resulting signed machine and [`atg.tag_cpu`](tag-ram.md) for its uniform hardware.

## Stop and assign

For a stage of size $Y$, `Scale.choose` rounds the base size $s$ up to the next integer and computes $X_0=C_S S$. The cutoffs are $\lfloor a\log_2 h\rfloor$ and $\lfloor\log_2(X_0/e)\rfloor$. Use `Scale.rate` to obtain the first cutoff from [the Section 10 constants](rounds.md). At least one round is selected. The exact $X_*=X_0/2^N$ is returned as a [dyadic reference](halving.md).

```zig
const std = @import("std");
const atg = @import("atg");
const I = atg.islands;

test "choose the stopping depth and keep adjacent labels together" {
    const a = std.testing.allocator;
    const scale = I.Scale{ .factors = 64, .pins = 3, .slots = 4,
        .copies = 2, .budget = 1001, .coefficient = 3, .first = 129 };
    const stop = try scale.choose();
    try std.testing.expectEqual(3, stop.depth);
    try std.testing.expectEqual(378, stop.final.numerator);

    const work = [_]u128{ 1, 7, 2, 4, 7, 3, 2, 6 };
    const l = try I.Layout.observe(&.{ &work, &.{ 2, 1, 0, 0, 0, 0, 0, 0 } });
    try l.bound(2);
    var row = try l.assign(a, &work);
    defer row.deinit();
    try row.verify(a, l, &work);
    try std.testing.expectEqualSlices(u128, &.{ 10, 9, 8, 5 }, row.loads);
    const labels = try row.gather(u8, a, "aAbBcCdDeEfFgGhH");
    defer a.free(labels);
    try std.testing.expectEqualStrings("bBfFeEcChHgGdDaA", labels);
}
```

Each descriptor may have different caps. `Layout.observe` takes the largest total and largest single cap across descriptors. Let those numbers be $L$ and $p$. Use the largest power of two $r$ up to the number of graph blocks with $rp\le L$. For a zero workload all blocks get their own cells. Sort by decreasing cap and then original position. Give every $r$-th block to the same cell. [The proof](../verify/AtgCheck/IslandDeal.lean) bounds each cell by $\lfloor 2L/r\rfloor$. `Layout.init` accepts public upper bounds instead of scanning descriptors.

## Prepare and execute

1. Issue [plans](tasks.md) and a shared ternary dictionary. A `family.Menu` lists `island_ram.Setting` values. Each setting specifies a plan with optional fixed inputs and a map from logical to physical pins. `family.Descriptor.order` lists elementary factors in graph-block order.
2. Call `family.Family.prepare` with the descriptors, dictionary, scale and limits. The family borrows the supplied descriptors and dictionary. It checks the maximum over local settings before assigning any choices. The resulting ordering is shared by all inputs with the same descriptor.
3. `family.emit` compiles a sequential RAM program per cell, using exactly the selected slots. Its result owns the programs and the permuted factor labels. `family.replay` compares a path in that common processor with the [packet verifier](task-packets.md). Pass logical pins in original elementary order and choices in original graph-block order.
4. `Images.stage` builds the common tag circuit, with the settings and exponent for each descriptor. Generation can be expensive. Use `Images.checkSize` to test the ratio between the physical word count and the scheduled cap before allocating a circuit.

The example passes the same messages to the two independent implementations of a shift by seven. The negative descriptor reverses the sign once more.

```zig
test "compare the common RAM with the two-packet verifier" {
    const a = std.testing.allocator;
    const G = atg.program.Gate;
    var r = try atg.tasks.replicas.compile(a, .{
        .program = .{ .bits = 2, .pins = &.{1},
            .gates = &.{ G.equal(1, 0), G.sign(0) } },
        .copies = 8, .interval = 1, .shifts = &.{ 7, 0 },
    }, .{
        .plan = .{ .records = 8192, .open_bits = 128, .message_bits = 1024,
            .task_ports = 32, .task_work = 10000,
            .block_work = 50000, .key_bits = 512 },
        .lookup = .{ .key_bits = 512, .scratch_bits = 32, .operations = 2048 },
        .advice = .{ .rows = 4096, .vertices = 40960, .operations = 2000000 },
    });
    defer r.deinit();
    const branch = atg.island_ram.Setting{ .plan = r.plan };
    const rows = [_]I.family.Descriptor{.{
        .blocks = &.{.{ .local = &.{branch}, .procedure = 2 }},
        .order = &.{0}, .exponent = -3, .negative = true,
    }};
    var family = try I.family.Family.prepare(a, &rows, r.dictionary, .{
        .factors = 1, .pins = 8, .slots = 1, .copies = 1,
        .budget = 1 << 27, .coefficient = 2, .first = 8,
    }, .{
        .packets = .{ .log_h = 18, .padded = 1024,
            .exchanged = 6144, .visits = 1536 },
        .settings = 1, .labels = 1, .multiple = 1, .c = 2,
        .traffic = 2, .ratio = 1,
    });
    defer family.deinit();
    var cpu = try I.family.emit(a, family, .{ .bits = 17 });
    defer cpu.deinit();
    try cpu.checkSize(1);
    const bits = [_]u1{ 1, 0, 0, 1, 0, 1, 0, 0 };
    const score = try I.family.replay(a, family, cpu, 0, &bits,
        &.{.{ .setting = 0, .shared = &bits }});
    try std.testing.expectEqual(1, score);
}
```

## What is bounded

[`accounting.measure`](../src/island_measure.zig) counts both message endpoints, all public headers, the allocated trie, partial transfers and packet visits. The procedure cost is a supplied bound for constructing the public plan. [`pack.Map`](../src/island_pack.zig) coalesces consecutive ranges and uses masks and shifts for unaligned copies. The model counts large-word accesses. The Zig simulator uses `u64` buffers. The finite RAM emitter uses direct table lookups and 5–128 bit words. Check its actual instruction count separately. The small examples exercise finite configurations outside the asymptotic parameter range.

[The cutoff estimate](../verify/AtgCheck/IslandLimit.lean) gives $D\le8X_*$ and $X_*\le4C_S D$. [Startup](../verify/AtgCheck/IslandStartup.lean) proves the allowance for public work and advice when the base is sufficiently large. [The compiler bound](../verify/AtgCheck/IslandCompiler.lean) counts a shared processor including padded calls, with size bounded by $D h^\kappa$ times a [polynomial in $\log h$](../verify/AtgCheck/IslandPoly.lean). Its hypotheses include the uniform word-program cost, upper bounds on headers and traffic, and a cap for each worker. [`Islands.launch`](../verify/AtgCheck/IslandReduction.lean) turns a sequence of signed substitution certificates into the initial comparison used by the [descent](descent.md). The estimates depend on those inputs and give no unconditional speedup for arbitrary circuits.
