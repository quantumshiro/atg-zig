//! Delimit std.zig.Ast nodes around the exact lexemes in their spans.
//! This extractor does not interpret operations or predict their answers.
const std = @import("std");
const Ast = std.zig.Ast;
const Index = Ast.Node.Index;
const Allocator = std.mem.Allocator;

const Span = struct {
    first: Ast.TokenIndex,
    last: Ast.TokenIndex,
    tag: Ast.Node.Tag,

    fn get(tree: Ast, node: Index) Span {
        return .{ .first = tree.firstToken(node), .last = tree.lastToken(node), .tag = tree.nodeTag(node) };
    }
    fn less(_: void, a: Span, b: Span) bool {
        return a.first < b.first or (a.first == b.first and a.last > b.last);
    }
    fn inside(s: Span, t: Span) bool {
        return t.first <= s.first and s.last <= t.last;
    }
};

pub const Document = struct {
    allocator: Allocator,
    tree: Ast,

    pub fn parse(a: Allocator, source: [:0]const u8) !Document {
        var tree = try Ast.parse(a, source, .zig);
        errdefer tree.deinit(a);
        if (tree.errors.len != 0) return error.InvalidSyntax;
        return .{ .allocator = a, .tree = tree };
    }

    pub fn deinit(self: *Document) void {
        self.tree.deinit(self.allocator);
        self.* = undefined;
    }

    pub fn lookup(self: Document, nodes: []const Index, name: []const u8) !Index {
        const t = self.tree;
        var found: ?Index = null;
        for (nodes) |node| {
            const token = switch (t.nodeTag(node)) {
                .fn_decl => blk: {
                    var one: [1]Index = undefined;
                    const proto = t.fullFnProto(&one, node) orelse return error.MissingFunction;
                    break :blk proto.name_token orelse continue;
                },
                .simple_var_decl, .global_var_decl, .local_var_decl, .aligned_var_decl => t.nodeMainToken(node) + 1,
                else => continue,
            };
            if (!std.mem.eql(u8, t.tokenSlice(token), name)) continue;
            if (found != null) return error.AmbiguousDeclaration;
            found = node;
        }
        return found orelse error.MissingDeclaration;
    }

    pub fn root(self: Document, name: []const u8) !Index {
        return self.lookup(self.tree.rootDecls(), name);
    }

    pub fn method(self: Document, record: []const u8, name: []const u8) !Index {
        const decl = self.tree.fullVarDecl(try self.root(record)) orelse return error.MissingRecord;
        var two: [2]Index = undefined;
        const container = self.tree.fullContainerDecl(&two, decl.ast.init_node.unwrap() orelse return error.MissingRecord) orelse return error.MissingRecord;
        return self.lookup(container.ast.members, name);
    }

    const Factory = struct {
        prototype: Index,
        prelude: []const Index,
        members: []const Index,
    };

    /// Only the direct final "return struct { ... };" pattern is accepted.
    /// Both short node lists may be backed by the caller's scratch buffers.
    fn factory(self: Document, name: []const u8, scratch: *[2][2]Index) !Factory {
        const tree = self.tree;
        const root_node = try self.root(name);
        if (tree.nodeTag(root_node) != .fn_decl) return error.MissingFactory;
        const proto, const body = tree.nodeData(root_node).node_and_node;
        const statements = tree.blockStatements(&scratch[0], body) orelse return error.MissingFactory;
        if (statements.len == 0) return error.MissingFactory;
        const last = statements[statements.len - 1];
        if (tree.nodeTag(last) != .@"return") return error.MissingFactory;
        const out = tree.nodeData(last).opt_node.unwrap() orelse return error.MissingFactory;
        const record = tree.fullContainerDecl(&scratch[1], out) orelse return error.MissingFactory;
        if (record.layout_token != null or record.ast.arg.unwrap() != null or
            tree.tokenTag(record.ast.main_token) != .keyword_struct) return error.UnsupportedRecord;
        return .{ .prototype = proto, .prelude = statements[0 .. statements.len - 1], .members = record.ast.members };
    }

    pub fn factoryMethod(self: Document, name: []const u8, member: []const u8) !Index {
        var scratch: [2][2]Index = undefined;
        const body = try self.factory(name, &scratch);
        const node = try self.lookup(body.members, member);
        if (self.tree.nodeTag(node) != .fn_decl) return error.MissingFunction;
        return node;
    }

    /// Render the generic function's signature, all local declarations
    /// preceding its return and every non-method declaration in the struct.
    /// This keeps aliases and compile-time guards in the checked context.
    pub fn writeFactory(self: Document, w: *std.Io.Writer, name: []const u8) !void {
        var scratch: [2][2]Index = undefined;
        const body = try self.factory(name, &scratch);
        try w.writeAll("(");
        try self.write(w, body.prototype);
        try w.writeAll(",[");
        for (body.prelude, 0..) |node, i| {
            if (i != 0) try w.writeAll(",\n    ");
            try self.write(w, node);
        }
        try w.writeAll("],[");
        var first = true;
        for (body.members) |node| {
            if (self.tree.nodeTag(node) == .fn_decl) continue;
            if (!first) try w.writeAll(",\n    ");
            try self.write(w, node);
            first = false;
        }
        try w.writeAll("])");
    }

    /// Emit every field in order, including any initializer. Methods
    /// and constants are selected separately by their lexical names.
    pub fn writeFields(self: Document, w: *std.Io.Writer, record: []const u8) !void {
        const tree = self.tree;
        const root_node = try self.root(record);
        const decl = tree.fullVarDecl(root_node) orelse return error.MissingRecord;
        var two: [2]Index = undefined;
        const body = tree.fullContainerDecl(&two, decl.ast.init_node.unwrap() orelse return error.MissingRecord) orelse return error.MissingRecord;
        if (tree.nodeTag(root_node) != .simple_var_decl or
            tree.tokenTag(decl.ast.mut_token) != .keyword_const or decl.visib_token == null or
            decl.ast.type_node.unwrap() != null or body.layout_token != null or
            tree.tokenTag(body.ast.main_token) != .keyword_struct) return error.UnsupportedRecord;
        try w.writeAll("[");
        var first = true;
        for (body.ast.members) |node| {
            if (tree.fullContainerField(node) == null) continue;
            if (!first) try w.writeAll(",\n    ");
            try self.write(w, node);
            first = false;
        }
        try w.writeAll("]");
    }

    /// Caller owns the slice. Its entries borrow the original source or
    /// static memory. Ast names start with '#' which is not a Zig lexeme.
    pub fn delimited(self: Document, node: Index) ![]const []const u8 {
        const t = self.tree;
        const a = self.allocator;
        const region = Span.get(t, node);
        var spans: std.ArrayList(Span) = .empty;
        defer spans.deinit(a);
        for (1..t.nodes.len) |i| {
            const n: Index = @enumFromInt(i);
            const main = t.nodeMainToken(n);
            if (main < region.first or main > region.last) continue;
            const s = Span.get(t, n);
            if (s.inside(region)) try spans.append(a, s);
        }
        std.mem.sort(Span, spans.items, {}, Span.less);
        var ends: std.ArrayList(Ast.TokenIndex) = .empty;
        defer ends.deinit(a);
        var output: std.ArrayList([]const u8) = .empty;
        errdefer output.deinit(a);
        var cursor: usize = 0;
        for (region.first..region.last + 1) |pos| {
            while (cursor < spans.items.len and spans.items[cursor].first == pos) : (cursor += 1) {
                const s = spans.items[cursor];
                if (cursor > 0 and spans.items[cursor - 1].first == pos and spans.items[cursor - 1].last == s.last) return error.AmbiguousNode;
                if (ends.getLastOrNull()) |end| if (s.last > end) return error.OverlappingNodes;
                try ends.append(a, s.last);
                try output.append(a, switch (s.tag) {
                    inline else => |tag| "#" ++ @tagName(tag),
                });
            }
            const lexeme = t.tokenSlice(@intCast(pos));
            if (lexeme.len == 0 or lexeme[0] == '#') return error.UnsupportedToken;
            for (lexeme) |ch| if (!std.ascii.isPrint(ch)) return error.UnsupportedToken;
            try output.append(a, lexeme);
            while (ends.getLastOrNull()) |end| {
                if (end != pos) break;
                _ = ends.pop();
                try output.append(a, "#");
            }
        }
        if (cursor != spans.items.len or ends.items.len != 0) return error.InvalidSpan;
        return output.toOwnedSlice(a);
    }

    pub fn write(self: Document, w: *std.Io.Writer, node: Index) !void {
        const tokens = try self.delimited(node);
        defer self.allocator.free(tokens);
        try w.writeAll("[");
        for (tokens, 0..) |tok, i| {
            if (i > 0) try w.writeAll(if (i % 12 == 0) ",\n    " else ",");
            try w.print("\"{f}\"", .{std.zig.fmtString(tok)});
        }
        try w.writeAll("]");
    }
};

test "tokens preserve spans including operator grouping" {
    const t = std.testing;
    const a = t.allocator;
    var doc = try Document.parse(a, "pub fn f(a: usize) usize { return 1 + a * 2; }");
    defer doc.deinit();
    const tokens = try doc.delimited(try doc.root("f"));
    defer a.free(tokens);
    try t.expectEqualStrings("#fn_decl", tokens[0]);
    var binary = false;
    var product = false;
    for (tokens) |s| {
        if (std.mem.eql(u8, s, "#add")) binary = true;
        if (std.mem.eql(u8, s, "#mul")) product = binary;
    }
    try t.expect(product);
    try t.expectError(error.MissingDeclaration, doc.root("g"));
    try t.expectError(error.InvalidSyntax, Document.parse(a, "fn bad{"));
}

test "root and record lookup do not conflate equal method names" {
    const t = std.testing;
    const a = t.allocator;
    var doc = try Document.parse(a, "const A = struct { fn f() void {} }; fn f() void {}");
    defer doc.deinit();
    try t.expect(try doc.root("f") != try doc.method("A", "f"));
    try t.expectError(error.MissingRecord, doc.method("f", "f"));
}

test "scalar records retain all fields and distinguish struct from union" {
    const t = std.testing;
    const a = t.allocator;
    var doc = try Document.parse(a, "pub const A = struct { x: i128, y: i32 = 1, pub fn g() void {} }; " ++
        "pub const B = union { x: i128, y: i32 };");
    defer doc.deinit();
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    try doc.writeFields(&out.writer, "A");
    try t.expectEqual(@as(usize, 2), std.mem.count(u8, out.written(), "#container_field_init"));
    try t.expect(std.mem.indexOf(u8, out.written(), "number_literal") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "fn_decl") == null);
    try t.expectError(error.UnsupportedRecord, doc.writeFields(&out.writer, "B"));
}

test "generic method extraction includes its factory's lexical context" {
    const t = std.testing;
    const a = t.allocator;
    var doc = try Document.parse(a, "pub fn Make(comptime K: type) type { const T = K; return struct { x: T, fn get() void {} }; } " ++
        "pub fn Other(comptime K: type) type { return struct { fn get() void {} }; } " ++
        "pub fn Bad() type { return union { fn get() void {} }; } fn get() void {}");
    defer doc.deinit();
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    try doc.writeFactory(&out.writer, "Make");
    for ([_][]const u8{ "#fn_proto_simple", "comptime", "T", "K", "#container_field_init" }) |token| {
        try t.expect(std.mem.indexOf(u8, out.written(), token) != null);
    }
    try t.expect(std.mem.indexOf(u8, out.written(), "get") == null);
    const member = try doc.factoryMethod("Make", "get");
    try t.expect(member != try doc.root("get"));
    try t.expect(member != try doc.factoryMethod("Other", "get"));
    try t.expectError(error.UnsupportedRecord, doc.factoryMethod("Bad", "get"));
    try t.expectError(error.MissingFactory, doc.factoryMethod("get", "get"));
}

test "generic method extraction rejects indirect returns and duplicate names" {
    const t = std.testing;
    const a = t.allocator;
    var doc = try Document.parse(a, "fn Duplicate() type { return struct { fn get() void {} fn get() void {} }; } " ++
        "fn Indirect() type { const T = struct { fn get() void {} }; return T; } " ++
        "fn Value() type { return struct { const get = 0; }; }");
    defer doc.deinit();
    try t.expectError(error.AmbiguousDeclaration, doc.factoryMethod("Duplicate", "get"));
    try t.expectError(error.MissingFactory, doc.factoryMethod("Indirect", "get"));
    try t.expectError(error.MissingFunction, doc.factoryMethod("Value", "get"));
}
