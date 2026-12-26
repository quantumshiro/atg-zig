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
