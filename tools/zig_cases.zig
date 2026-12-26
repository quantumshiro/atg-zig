//! Fresh syntax traces from the compiler's parser. The imported
//! universal theorems compute and reason about the same typed
//! program whose syntax is checked below.
const std = @import("std");
const sources = @import("zig_sources");
const Document = @import("zig_ast.zig").Document;
const Writer = std.Io.Writer;
const Allocator = std.mem.Allocator;

const Kernel = struct {
    name: []const u8,
    proof: []const u8,
    pointer: bool = false,
};

pub fn emit(a: Allocator, w: *Writer) !void {
    try w.writeAll("\nnamespace ZigSourceCheck\nopen AtgCheck.Zig\n");
    try checkFile(a, w, "layout", sources.layout, &.{
        .{ .name = "size", .proof = "Size" },
        .{ .name = "encode", .proof = "Encode" },
        .{ .name = "decode", .proof = "Decode" },
        .{ .name = "contains", .proof = "Contains" },
        .{ .name = "checkSet", .proof = "CheckSet" },
        .{ .name = "permutation", .proof = "Permutation" },
        .{ .name = "mask", .proof = "Mask" },
        .{ .name = "groupedShape", .proof = "Group" },
    });
    try checkFile(a, w, "exterior", sources.exterior, &.{
        .{ .name = "splitSign", .proof = "Sign" },
    });
    try checkFile(a, w, "algebra", sources.algebra, &.{
        .{ .name = "gcd", .proof = "Gcd" },
    });
    try checkFile(a, w, "combinatorics", sources.combinatorics, &.{
        .{ .name = "binomial", .proof = "Choose" },
        .{ .name = "multinomial", .proof = "Multinomial" },
        .{ .name = "subset", .proof = "Subset", .pointer = true },
        .{ .name = "subsetIndex", .proof = "SubsetIndex" },
        .{ .name = "nextSubset", .proof = "NextSubset", .pointer = true },
    });
    try w.writeAll(
        \\theorem round_trips : Inverses Kernels.encode Kernels.decode := AtgCheck.Zig.inverse
        \\theorem color_splice : Sign.Splice Kernels.splitSign := Sign.splice_correct
        \\theorem subset_order : Combinations.Bijection Kernels.subsetIndex Kernels.subset := Combinations.source_order
        \\theorem subset_successor : NextSubset.Successor Kernels.nextSubset := NextSubset.successor
        \\#print axioms subset_order
        \\#print axioms subset_successor
        \\#print axioms round_trips
        \\#print axioms color_splice
        \\end ZigSourceCheck
        \\
    );
}

fn checkFile(a: Allocator, w: *Writer, file: []const u8, source: [:0]const u8, kernels: []const Kernel) !void {
    var doc = try Document.parse(a, source);
    defer doc.deinit();
    try w.print("theorem imports_{s} : Aliases\n    ", .{file});
    try doc.write(w, try doc.root("std"));
    try w.writeAll("\n    ");
    try doc.write(w, try doc.root("math"));
    try w.writeAll(" := ⟨rfl,rfl⟩\n");
    for (kernels) |k| {
        try w.print("def ast_{s} : Tokens := ", .{k.name});
        try doc.write(w, try doc.root(k.name));
        if (k.pointer) {
            try w.print("\ntheorem checked_{s} : Pointer.Aligned ast_{s} Kernels.{s} {s}.Correct :=\n", .{ k.name, k.name, k.name, k.proof });
            try w.print("  Pointer.certified (by rfl) rfl rfl {s}.correct\n#print axioms checked_{s}\n", .{ k.proof, k.name });
            continue;
        }
        try w.print("\ntheorem checked_{s} : Aligned ast_{s} Kernels.{s} {s}.Correct :=\n", .{ k.name, k.name, k.name, k.proof });
        try w.print("  ⟨by rfl,by rfl,{s}.correct⟩\n#print axioms checked_{s}\n", .{ k.proof, k.name });
    }
}
