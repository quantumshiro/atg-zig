# Packed task verification in Section 11

[`atg.task_packets`](../src/task_packets.zig) turns a [task plan](tasks.md) into a set of short programs. Each input or message endpoint has its own local address. A marker carries the length of the next dictionary key. Its bits are read one by one from initialized memory. The next row records a ternary answer.

```zig
const std = @import("std");
const atg = @import("atg");
const packet = atg.task_packets;

test "check an eight-lane assignment with a shifted shared wire" {
    const a = std.testing.allocator;
    const G = atg.program.Gate;
    var t = try atg.tasks.replicas.compile(a, .{
        .program = .{ .bits = 2, .pins = &.{1},
            .gates = &.{ G.equal(1, 0), G.sign(0) } },
        .copies = 8, .interval = 1, .shifts = &.{7, 0},
    }, .{
        .plan = .{ .records = 8192, .open_bits = 128, .message_bits = 1024,
            .task_ports = 32, .task_work = 10000, .block_work = 50000,
            .key_bits = 512 },
        .lookup = .{ .key_bits = 512, .scratch_bits = 32, .operations = 2048 },
        .advice = .{ .rows = 4096, .vertices = 40960, .operations = 2000000 },
    });
    defer t.deinit();

    var p = try packet.Program.compile(a, t.plan, .{
        .log_h = 18, .padded = 1024, .exchanged = 6144, .visits = 1536,
    });
    defer p.deinit();
    const bits = [_]u1{ 1, 0, 0, 1, 0, 1, 0, 0 };
    var trace = try packet.issue(a, p, t.dictionary, &bits, &bits);
    defer trace.deinit();
    try std.testing.expectEqual(-1,
        try trace.check(a, p, t.dictionary, &bits, &bits));
    try std.testing.expectEqual(6, trace.crossing_queries);
    try std.testing.expectEqual(1536, p.report.visits);
}
```

The program borrows the plan and its recipes. The proof owns the packed records, answer list and sorting messages. In the example each task has eight queries. The traces have 401 and 337 rows before padding. Each padded trace contains eight packets of 64 records. Six keys span two packets. The product is negative because three sign gates read a one.

## What the checker does

* `Program.compile` computes every address, query position and packet size before seeing the input. The budgets aggregate padded records, exchanged records and large-word visits over all tasks.
* `issue` creates a candidate trace. `Proof.check` compares initialization against the supplied assignment, enforces the public sequence of addresses, and checks canonical padding. A nonzero forced message bit gives weight zero. A missing dictionary entry fails verification.
* `local` sees two packets. It reads the complete key for every marker in the left packet and checks the recorded answer in the common dictionary. `Proof.check` multiplies these local answers.
* [Tiled Batcher sorting](../src/feedback_tiles.zig) checks memory independently. For high displacement bits the partner packet is obtained by XOR. Each verifier checks its own outgoing records and its portion of the sorted sequence. Even a false read that preserves the dictionary answer fails this check.

## Bounds and scope

For $n$ records, use $r=2(\lfloor\log_2 n\rfloor+1)+5$ bits per record. Choose the largest power of two $t$ with $100rt\le h$. Pad to $2^a$ packets of $t=2^b$ records. The charged visit count is $2^a(6+2\ell)$, where $\ell$ is the number of Batcher layers. A common table for two trace and two instruction packets reserves $4rt+64+4(a+b)+4\log_2 h$ input bits. The host evaluates the table on demand. It stores packed chronological rows in `u64` words and expands the memory records during replay. The count measures operations on large words in (11.2). Host time and space also depend on the number of records and the dictionary.

[`Packets.regular`](../verify/AtgCheck/PacketLimits.lean) gives a sufficient large-$h$ threshold for polynomially bounded task size and a bound of $2^{h/2}$ common table bits. The finite Zig instance checks the required inequalities directly. Its public `log_h` is a `u6`, the address and time fields are limited to 29 bits each, and each record has at most 63 bits.

[`Packets.complete`](../verify/AtgCheck/PacketBuilt.lean) constructs a verifier for every task block whose keys fit. The general construction uses a simple initialization area with spare marker cells. The Zig compiler stores consecutive endpoint bits and then headers. Both use the same [write and read condition](../verify/AtgCheck/PacketRun.lean). [`Program.unique`](../verify/AtgCheck/PacketProgram.lean) proves that each assignment has a unique receipt, preserving both signed sums and absolute path counts. [Generated examples](../tools/packets_cases.zig) check the finite packing calculations, all sixteen answers and the sign against Lean.
