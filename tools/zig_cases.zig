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
    try checkScalars(a, w);
    try checkMatrix(a, w);
    try checkTensor(a, w);
    try w.writeAll(
        \\theorem exact_ops : Family.Specializations := Family.specializations
        \\#print axioms exact_ops
        \\theorem exact_matrices : Dense.Mtx.Specializations := Dense.Mtx.specializations
        \\#print axioms exact_matrices
        \\theorem exact_tensors : Dense.Ten.Specializations := Dense.Ten.specializations
        \\#print axioms exact_tensors
        \\theorem round_trips : Inverses Kernels.encode Kernels.decode := AtgCheck.Zig.inverse
        \\theorem color_splice : Sign.Splice Kernels.splitSign := Sign.splice_correct
        \\theorem subset_order : Combinations.Bijection Kernels.subsetIndex Kernels.subset := Combinations.source_order
        \\theorem subset_successor : NextSubset.Successor Kernels.nextSubset := NextSubset.successor
        \\theorem scalar_round_trips : Scalar.RoundTrips Scalar.Fraction.toDyadic Scalar.Dyad.toRational :=
        \\  Scalar.round_trips
        \\theorem transfer_rounding : Scalar.Fraction.TransferCorrect Scalar.Fraction.roundBinary :=
        \\  Scalar.Fraction.transfer_correct
        \\#print axioms scalar_round_trips
        \\#print axioms transfer_rounding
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

fn checkScalars(a: Allocator, w: *Writer) !void {
    var doc = try Document.parse(a, sources.algebra);
    defer doc.deinit();
    try w.writeAll("theorem scalar_errors : Scalar.errors = ");
    try doc.write(w, try doc.root("Error"));
    try w.writeAll(" := by rfl\n");
    try record(w, doc, "Rational", "Fraction", "rationalFields", "ratConstant", &.{
        "int",      "init",        "normalized", "add", "sub", "mul", "div", "neg", "eql", "order",
        "toDyadic", "roundBinary", "multiple",
    });
    try record(w, doc, "Dyadic", "Dyad", "dyadicFields", "dyadConstant", &.{
        "init", "pow2",     "normalize",       "add",        "sub",    "combine",    "neg", "mul", "div",
        "eql",  "multiple", "denominatorBits", "logAbsCeil", "height", "toRational",
    });
    try factory(w, doc, "Family", "Ops", "Ops", &.{ "fromInt", "eql", "check", "add", "sub", "neg", "mul", "div", "pow", "conj" });
    try factory(w, doc, "Family", "PrimeField", "Residue", &.{ "int", "eql", "add", "sub", "neg", "mul", "div" });
    try factory(w, doc, "Family", null, "Trial", &.{"isPrime"});
}

fn checkMatrix(a: Allocator, w: *Writer) !void {
    var doc = try Document.parse(a, sources.matrix);
    defer doc.deinit();
    try w.writeAll("theorem imports_matrix : Dense.MatrixImports");
    for ([_][]const u8{ "std", "math", "alg", "Allocator" }) |name| {
        try w.writeAll("\n    ");
        try doc.write(w, try doc.root(name));
    }
    try w.writeAll(" := ⟨rfl,rfl,rfl,rfl⟩\n");
    try factory(w, doc, "Dense", "Matrix", "Mtx", &.{ "init", "fromSlice", "clone", "deinit", "row", "get", "set", "eql", "identity", "transpose", "submatrix", "swapRows", "add", "mul", "kronecker" });
}

fn checkTensor(a: Allocator, w: *Writer) !void {
    var doc = try Document.parse(a, sources.tensor);
    defer doc.deinit();
    try w.writeAll("theorem imports_tensor : Dense.TensorImports");
    for ([_][]const u8{ "std", "math", "alg", "Allocator", "layout", "Matrix" }) |name| {
        try w.writeAll("\n    ");
        try doc.write(w, try doc.root(name));
    }
    try w.writeAll(" := ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩\n");
    try factory(w, doc, "Dense", "Tensor", "Ten", &.{ "init", "fromSlice", "clone", "deinit", "get", "set", "sameShape", "eql", "supportSize", "scale", "add", "sub", "combine", "inner", "product" });
}

fn factory(w: *Writer, doc: Document, language: []const u8, maker: ?[]const u8, scope: []const u8, methods: []const []const u8) !void {
    const name = maker orelse scope;
    if (maker != null) {
        try w.print("def ast_{s}_factory : Family.Factory := ", .{name});
        try doc.writeFactory(w, name);
        try w.print("\ntheorem checked_{s}_factory : {s}.{s}.context = ast_{s}_factory :=\n  by rfl\n#print axioms checked_{s}_factory\n", .{ name, language, scope, name, name });
    }
    for (methods) |m| {
        try w.print("def ast_{s}_{s} : Tokens := ", .{ name, m });
        try doc.write(w, if (maker != null) try doc.factoryMethod(name, m) else try doc.root(m));
        try w.print("\ntheorem checked_{s}_{s} : {s}.Aligned ast_{s}_{s} {s}.{s}.{s} ", .{ name, m, language, name, m, language, scope, m });
        try w.print("{s}.{s}.{c}{s}Correct :=\n", .{ language, scope, std.ascii.toUpper(m[0]), m[1..] });
        try w.print("  ⟨by rfl,by rfl,{s}.{s}.{s}_correct⟩\n#print axioms checked_{s}_{s}\n", .{ language, scope, m, name, m });
    }
}

fn record(w: *Writer, doc: Document, name: []const u8, scope: []const u8, fields: []const u8, constant: []const u8, methods: []const []const u8) !void {
    try w.print("theorem fields_{s} : Scalar.{s} = ", .{ name, fields });
    try doc.writeFields(w, name);
    try w.writeAll(" := by rfl\n");
    for ([_][]const u8{ "zero", "one" }, 0..) |literal, i| {
        try w.print("theorem literal_{s}_{s} : Scalar.{s} \"{s}\" {d} = ", .{ name, literal, constant, literal, i });
        try doc.write(w, try doc.method(name, literal));
        try w.writeAll(" := by rfl\n");
    }
    for (methods) |m| {
        try w.print("def ast_{s}_{s} : Tokens := ", .{ name, m });
        try doc.write(w, try doc.method(name, m));
        try w.print("\ntheorem checked_{s}_{s} : Scalar.Aligned ast_{s}_{s} Scalar.{s}.{s} ", .{ name, m, name, m, scope, m });
        try w.print("Scalar.{s}.{c}{s}Correct :=\n", .{ scope, std.ascii.toUpper(m[0]), m[1..] });
        try w.print("  ⟨by rfl,by rfl,Scalar.{s}.{s}_correct⟩\n#print axioms checked_{s}_{s}\n", .{ scope, m, name, m });
    }
}
