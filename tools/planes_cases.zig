//! Signed digits, sparse borrows and weighted contractions from §10.
const std = @import("std");
const atg = @import("atg");
const p = atg.planes;
const Sum = atg.wide.Sum;
const emitSum = atg.lean_export.sparseSum;

pub fn emit(a: std.mem.Allocator, w: *std.Io.Writer) !void {
    const budget = p.Budget{ .storage = .{ .digits = 32, .cells = 64 }, .terms = 64, .operations = 4000 };
    const e = 1_000_000_000_000;
    var x = try Sum.fromAtom(a, .{ .m = -1, .exp = 0 });
    defer x.deinit(a);
    try x.add(a, .{ .m = 1, .exp = e }, false);
    const entries = [_]Sum{x};
    const table = try p.Table.integer(&entries, e);
    var r = try p.Expansion.init(a, table, budget.storage);
    defer r.deinit();
    try r.verify(table, budget.storage);
    var rebuilt = try r.recover(a, 0);
    defer rebuilt.deinit(a);
    var weight = try r.runs[1].weight(a);
    defer weight.deinit(a);
    try w.print(
        \\
        \\namespace SignedPlanes
        \\open AtgCheck.Planes AtgCheck.Binary
        \\theorem borrow_position : signed ((2:ℤ)^1000000000000 - 1) 678123456789 = {d} :=
        \\  gap_digit (by decide) (by decide)
        \\theorem breakpoints : ({d} : ℤ) = 1 ∧ ({d} : ℤ) = 1000000000000 := by decide +kernel
        \\theorem gap_mass : AtgCheck.Binary.eq [(1,true),(1000000000000,false)]
    , .{ try table.at(0, 678123456789), r.runs[1].lo, r.runs[1].hi });
    try w.writeAll(" ");
    try emitSum(w, weight);
    try w.writeAll(" = true := by decide +kernel\ntheorem reassembly : AtgCheck.Binary.eq ");
    try emitSum(w, x);
    try w.writeAll(" ");
    try emitSum(w, rebuilt);
    try w.writeAll(" = true := by decide +kernel\n");
    var v: [6]Sum = @splat(.{});
    defer for (&v) |*s| s.deinit(a);
    for (&v, [_]i64{ 3, -5, 0, 8, -2, 7 }) |*s, n| s.* = try Sum.fromInt(a, n);
    const sites = [_]p.Site{
        .{ .ids = &.{ 0, 1 }, .table = try p.Table.integer(v[0..4], 4) },
        .{ .ids = &.{1}, .table = try p.Table.integer(v[4..], 3) },
    };
    var c = try p.select(a, &sites, &.{ 2, 1 });
    defer c.deinit(a);
    try w.print(
        \\theorem common : [signed 3 2, signed (-5) 2, signed 0 2, signed 8 2] = [{d},{d},{d},{d}] ∧
        \\    [signed (-2) 1, signed 7 1] = [{d},{d}] ∧ (2+1:ℤ) = {d} := by decide +kernel
        \\
    , .{ c.gates[0].data[0], c.gates[0].data[1], c.gates[0].data[2], c.gates[0].data[3], c.gates[1].data[0], c.gates[1].data[1], c.exponent });
    var y = try p.contract(a, 2, &.{0}, &sites, budget);
    defer y.deinit();
    for (y.data, 0..) |s, i| {
        try w.print("theorem output{d} : AtgCheck.Binary.eq (integer ({s})) ", .{ i, if (i == 0) "3*(-2) + (-5)*7" else "0*(-2) + 8*7" });
        try emitSum(w, s);
        try w.writeAll(" = true := by decide +kernel\n");
    }
    try w.writeAll("end SignedPlanes\n");
}
