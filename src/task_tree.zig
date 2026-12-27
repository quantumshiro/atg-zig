//! Local contraction trees and the finite dictionary of §10.
//! A node sees its arguments in order. Reusing a slice ties the
//! corresponding bits. All bound bits are summed within that node.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;

pub const Limits = struct {
    key_bits: usize,
    scratch_bits: usize,
    /// Bound on scalar table reads, bit moves, products, sums and
    /// digit extractions to prepare one answer.
    operations: u128,
};

pub const Leaf = struct {
    legs: u8,
    copies: usize = 1,
    shifts: [4]usize = @splat(0),
    uniform: bool = true,
    /// One row in uniform mode, one per replica otherwise.
    data: []const i8,

    fn row(leaf: Leaf) usize {
        return @as(usize, 1) << @intCast(leaf.legs);
    }
    fn validate(leaf: Leaf, inputs: usize) !void {
        if (leaf.legs > 4 or leaf.copies == 0 or !math.isPowerOfTwo(leaf.copies)) return error.InvalidLeaf;
        if (inputs != try math.mul(usize, leaf.legs, leaf.copies)) return error.InvalidLeaf;
        for (leaf.shifts, 0..) |s, i| {
            if (s >= leaf.copies or (i >= leaf.legs and s != 0)) return error.InvalidShift;
        }
        if (leaf.data.len != try math.mul(usize, leaf.row(), if (leaf.uniform) 1 else leaf.copies)) return error.InvalidLeaf;
        for (leaf.data) |v| if (v < -1 or v > 1) return error.InvalidDigit;
    }

    fn run(leaf: Leaf, input: []const u1) i8 {
        var v: i8 = 1;
        for (0..leaf.copies) |r| {
            var index: usize = 0;
            for (0..leaf.legs) |j| {
                index = 2 * index + input[j * leaf.copies + (r ^ leaf.shifts[j])];
            }
            const start = if (leaf.uniform) 0 else r * leaf.row();
            v *= leaf.data[start + index];
        }
        return v;
    }
};

pub const Source = enum(u2) { argument, bound, zero, one };
pub const Slice = struct {
    source: Source,
    first: usize = 0,
    count: usize = 1,
    shift: usize = 0,

    fn validate(s: Slice, inputs: usize, summed: usize) !void {
        if (s.count == 0 or (s.shift != 0 and (!math.isPowerOfTwo(s.count) or s.shift >= s.count))) return error.InvalidSlice;
        switch (s.source) {
            .argument, .bound => {
                const len = if (s.source == .argument) inputs else summed;
                if (s.first > len or s.count > len - s.first) return error.InvalidSlice;
            },
            .zero, .one => if (s.first != 0 or s.shift != 0) return error.InvalidSlice,
        }
    }

    fn bit(s: Slice, i: usize, input: []const u1, bound: usize) u1 {
        const j = s.first + (i ^ s.shift);
        return switch (s.source) {
            .argument => input[j],
            .bound => @truncate(bound >> @intCast(j)),
            .zero => 0,
            .one => 1,
        };
    }
};

pub const Child = struct { root: usize, fields: []const Slice };
pub const Join = struct {
    summed: usize = 0,
    level: usize = 0,
    children: []const Child,
};

pub const Node = struct {
    inputs: usize,
    body: union(enum) { leaf: Leaf, join: Join },
};

pub const Tree = struct {
    /// Children are disjoint consecutive subtrees in postfix order.
    /// The root is last. Sharing a child by an extra reference is illegal.
    nodes: []const Node,

    pub fn fromLeaf(leaf: Leaf) !Node {
        const n = try math.mul(usize, leaf.legs, leaf.copies);
        try leaf.validate(n);
        return .{ .inputs = n, .body = .{ .leaf = leaf } };
    }

    pub fn prepare(tree: Tree, a: A, limit: Limits) !Prepared {
        if (tree.nodes.len == 0) return error.InvalidTree;
        const inputs = tree.nodes[tree.nodes.len - 1].inputs;
        if (inputs > limit.key_bits or tree.nodes.len > limit.key_bits - inputs) return error.KeyTooLong;
        var out = Encoder{ .a = a, .cap = limit.key_bits - inputs };
        defer out.data.deinit(a);
        try out.nat(tree.nodes.len);
        const info = try a.alloc(Info, tree.nodes.len);
        errdefer a.free(info);
        var used: usize = 0;
        for (tree.nodes, info, 0..) |node, *record, i| {
            try out.nat(node.inputs);
            record.* = .{ .start = used, .first = i, .cost = 0 };
            if (node.inputs > limit.scratch_bits - used) return error.ScratchExceeded;
            used += node.inputs;
            switch (node.body) {
                .leaf => |leaf| {
                    try out.bit(0);
                    try leaf.validate(node.inputs);
                    try out.nat(leaf.legs);
                    try out.nat(leaf.copies);
                    for (leaf.shifts[0..leaf.legs]) |s| try out.nat(s);
                    try out.bit(@intFromBool(leaf.uniform));
                    for (leaf.data) |v| {
                        try out.bit(@intFromBool(v != 0));
                        if (v != 0) try out.bit(@intFromBool(v < 0));
                    }
                    record.cost = @as(u128, leaf.copies) * (leaf.legs + 2);
                },
                .join => |join| {
                    if (join.children.len == 0 or join.children.len > i) return error.InvalidTree;
                    if (join.summed >= @bitSizeOf(usize)) return error.TooManyBoundBits;
                    try out.bit(1);
                    try out.nat(join.summed);
                    try out.nat(join.level);
                    try out.nat(join.children.len);
                    var cost: u128 = 1;
                    var next = i;
                    // Verify exact child boundaries before any scratch access.
                    var index = join.children.len;
                    while (index != 0) {
                        index -= 1;
                        const child = join.children[index];
                        if (next == 0 or child.root != next - 1) return error.InvalidTree;
                        next = info[child.root].first;
                    }
                    record.first = next;
                    for (join.children) |child| {
                        try out.nat(child.fields.len);
                        var n: usize = 0;
                        for (child.fields) |s| {
                            try s.validate(node.inputs, join.summed);
                            n = try math.add(usize, n, s.count);
                            try out.bit(@truncate(@intFromEnum(s.source) >> 1));
                            try out.bit(@truncate(@intFromEnum(s.source)));
                            try out.nat(s.first);
                            try out.nat(s.count);
                            try out.nat(s.shift);
                        }
                        if (n != tree.nodes[child.root].inputs) return error.InvalidSlice;
                        cost = try math.add(u128, cost, try math.add(u128, info[child.root].cost, @as(u128, n) + 1));
                    }
                    record.cost = try math.add(u128, 1, try math.mul(u128, cost, assignments(join.summed)));
                },
            }
            if (record.cost > limit.operations) return error.OperationBudgetExceeded;
        }
        if (info[info.len - 1].first != 0) return error.InvalidTree;
        return .{ .allocator = a, .tree = tree, .inputs = inputs, .info = info, .scratch_bits = used, .header = try out.data.toOwnedSlice(a) };
    }
};

const Encoder = struct {
    a: A,
    cap: usize,
    data: std.ArrayList(u1) = .empty,

    fn bit(w: *Encoder, b: u1) !void {
        if (w.data.items.len == w.cap) return error.KeyTooLong;
        try w.data.append(w.a, b);
    }
    /// Elias gamma coding of n+1, including maxInt(usize).
    fn nat(w: *Encoder, n: usize) !void {
        const m = @as(u128, n) + 1;
        const bits = 128 - @clz(m);
        for (1..bits) |_| try w.bit(0);
        var left = bits;
        while (left != 0) {
            left -= 1;
            try w.bit(@truncate(m >> @intCast(left)));
        }
    }
};

fn assignments(k: usize) usize {
    return @as(usize, 1) << @intCast(k);
}

const Info = struct { start: usize, first: usize, cost: u128 };
const Frame = struct {
    current: usize,
    bound: usize = 0,
    child: usize = 0,
    term: i8 = 1,
    total: i128 = 0,
};

fn levelDigit(z: i128, k: usize) i8 {
    if (k >= @bitSizeOf(i128) or @abs(z) & (@as(u128, 1) << @intCast(k)) == 0) return 0;
    return if (z < 0) -1 else 1;
}

/// A prepared tree borrows all of its nodes, slices and leaf entries.
/// The input must remain immutable. Evaluation uses an explicit stack
/// bounded by the node count, including for deeply nested recipes.
pub const Prepared = struct {
    allocator: A,
    tree: Tree,
    inputs: usize,
    scratch_bits: usize,
    header: []const u1,
    info: []const Info,

    pub fn deinit(p: *Prepared) void {
        p.allocator.free(p.header);
        p.allocator.free(p.info);
        p.* = undefined;
    }

    pub fn cost(p: Prepared) u128 {
        return p.info[p.info.len - 1].cost;
    }
    pub fn keyBits(p: Prepared) usize {
        return p.header.len + p.inputs;
    }
    pub fn key(p: Prepared, a: A, input: []const u1) ![]u1 {
        if (input.len != p.inputs) return error.InvalidShape;
        const out = try a.alloc(u1, p.keyBits());
        @memcpy(out[0..p.header.len], p.header);
        @memcpy(out[p.header.len..], input);
        return out;
    }

    fn values(p: Prepared, scratch: []u1, i: usize) []u1 {
        return scratch[p.info[i].start..][0..p.tree.nodes[i].inputs];
    }

    fn run(p: Prepared, scratch: []u1, frames: []Frame) i8 {
        var len: usize = 1;
        frames[0] = .{ .current = p.tree.nodes.len - 1 };
        while (true) {
            const f = &frames[len - 1];
            const args = p.values(scratch, f.current);
            const result = switch (p.tree.nodes[f.current].body) {
                .leaf => |leaf| leaf.run(args),
                .join => |join| result: {
                    if (f.child < join.children.len) {
                        const sub = join.children[f.child];
                        const dest = p.values(scratch, sub.root);
                        var n: usize = 0;
                        for (sub.fields) |s| {
                            for (0..s.count) |i| dest[n + i] = s.bit(i, args, f.bound);
                            n += s.count;
                        }
                        f.child += 1;
                        frames[len] = .{ .current = sub.root };
                        len += 1;
                        continue;
                    }
                    // At most 2^summed ternary terms. This fits i128
                    // even at the largest enumerable usize assignment.
                    f.total += f.term;
                    f.bound += 1;
                    if (f.bound < assignments(join.summed)) {
                        f.child = 0;
                        f.term = 1;
                        continue;
                    }
                    break :result levelDigit(f.total, join.level);
                },
            };
            len -= 1;
            if (len == 0) return result;
            frames[len - 1].term *= result;
        }
    }

    /// Exact single-key evaluation without building the full dictionary.
    pub fn evaluate(p: Prepared, a: A, input: []const u1) !i8 {
        if (input.len != p.inputs) return error.InvalidShape;
        const scratch = try a.alloc(u1, p.scratch_bits);
        defer a.free(scratch);
        const frames = try a.alloc(Frame, p.tree.nodes.len);
        defer a.free(frames);
        @memcpy(p.values(scratch, p.tree.nodes.len - 1), input);
        return p.run(scratch, frames);
    }
};

pub const Advice = struct {
    /// Total number of root assignments before coalescing identical keys.
    rows: usize,
    operations: u128,
    /// Total trie vertices, including the root.
    vertices: usize,
};

const Vertex = struct {
    next: [2]?usize = .{ null, null },
    answer: ?i8 = null,
};

/// Self-delimiting headers plus a fixed number of argument bits.
/// All keys for the supplied recipes are generated. Unknown, truncated
/// and overlong keys are mapped to zero by the same transition rule.
pub const Dictionary = struct {
    allocator: A,
    vertices: []const Vertex,
    rows: usize,
    unique: usize,
    operations: u128,
    max_bits: usize,

    pub fn deinit(d: *Dictionary) void {
        d.allocator.free(d.vertices);
        d.* = undefined;
    }
    fn edge(a: A, nodes: *std.ArrayList(Vertex), from: usize, bit: u1, cap: usize) !usize {
        if (nodes.items[from].next[bit]) |to| return to;
        if (nodes.items[from].answer != null) return error.KeyCollision;
        const n = nodes.items.len;
        if (n >= cap) return error.DictionaryTooLarge;
        try nodes.append(a, .{});
        nodes.items[from].next[bit] = n;
        return n;
    }

    pub fn compile(a: A, recipes: []const Prepared, limit: Advice) !Dictionary {
        if (limit.vertices == 0) return error.DictionaryTooLarge;
        var vertices: std.ArrayList(Vertex) = .empty;
        defer vertices.deinit(a);
        try vertices.append(a, .{});
        var rows: usize = 0;
        var ops: u128 = 0;
        var max_bits: usize = 0;
        var unique: usize = 0;
        for (recipes) |p| {
            if (p.inputs >= @bitSizeOf(usize)) return error.DictionaryTooLarge;
            const count = assignments(p.inputs);
            if (count > limit.rows - rows) return error.DictionaryTooLarge;
            const cost = try math.add(u128, p.cost(), p.keyBits());
            if (cost > (limit.operations - ops) / count) return error.OperationBudgetExceeded;
            ops += cost * count;
            rows += count;
            max_bits = @max(max_bits, p.keyBits());
        }
        for (recipes) |p| {
            const scratch = try a.alloc(u1, p.scratch_bits);
            defer a.free(scratch);
            const frames = try a.alloc(Frame, p.tree.nodes.len);
            defer a.free(frames);
            const input = p.values(scratch, p.tree.nodes.len - 1);
            var start: usize = 0;
            for (p.header) |b| start = try edge(a, &vertices, start, b, limit.vertices);
            for (0..assignments(p.inputs)) |x| {
                var curr = start;
                for (input, 0..) |*b, i| {
                    b.* = @truncate(x >> @intCast(p.inputs - 1 - i));
                    curr = try edge(a, &vertices, curr, b.*, limit.vertices);
                }
                const value = p.run(scratch, frames);
                const slot = &vertices.items[curr];
                if (slot.next[0] != null or slot.next[1] != null) return error.KeyCollision;
                if (slot.answer) |v| {
                    if (v != value) return error.KeyCollision;
                } else {
                    slot.answer = value;
                    unique += 1;
                }
            }
        }
        return .{ .allocator = a, .vertices = try vertices.toOwnedSlice(a), .rows = rows, .unique = unique, .operations = ops, .max_bits = max_bits };
    }

    /// One transition per bit, including after a miss.
    pub fn lookup(d: Dictionary, bits: []const u1) i8 {
        var at: ?usize = 0;
        for (bits) |b| {
            if (at) |i| at = d.vertices[i].next[b];
        }
        return if (at) |i| d.vertices[i].answer orelse 0 else 0;
    }

    /// Replay a complete serialized key. A missing entry and a
    /// recorded zero are distinct outcomes of trace verification.
    pub fn require(d: Dictionary, bits: []const u1) !i8 {
        var next: usize = 0;
        for (bits) |bit| next = d.vertices[next].next[bit] orelse return error.MissingRecipe;
        return d.vertices[next].answer orelse error.MissingRecipe;
    }

    pub fn query(d: Dictionary, p: Prepared, input: []const u1) !i8 {
        if (input.len != p.inputs) return error.InvalidShape;
        var next: usize = 0;
        for (p.header) |b| next = d.vertices[next].next[b] orelse return error.MissingRecipe;
        for (input) |b| next = d.vertices[next].next[b] orelse return error.MissingRecipe;
        return d.vertices[next].answer orelse error.MissingRecipe;
    }
};

const trial = Limits{ .key_bits = 1024, .scratch_bits = 128, .operations = 2048 };
const space = Advice{ .rows = 32, .operations = 40000, .vertices = 1024 };

const example_nodes = [_]Node{
    .{ .inputs = 2, .body = .{ .leaf = .{ .legs = 2, .data = &.{ -1, -1, 1, 0 } } } },
    .{ .inputs = 1, .body = .{ .leaf = .{ .legs = 1, .data = &.{ 1, 1 } } } },
    .{ .inputs = 1, .body = .{ .join = .{
        .summed = 1,
        .level = 1,
        .children = &.{
            .{ .root = 0, .fields = &.{ .{ .source = .argument }, .{ .source = .bound } } },
            .{ .root = 1, .fields = &.{.{ .source = .bound }} },
        },
    } } },
    .{ .inputs = 1, .body = .{ .join = .{
        .children = &.{.{ .root = 2, .fields = &.{.{ .source = .argument }} }},
    } } },
};

fn checkTree(a: A) !void {
    var p = try (Tree{ .nodes = &example_nodes }).prepare(a, trial);
    defer p.deinit();
    try t.expectEqual(-1, try p.evaluate(a, &.{0}));
    try t.expectEqual(0, try p.evaluate(a, &.{1}));
    var d = try Dictionary.compile(a, &.{ p, p }, space);
    defer d.deinit();
    try t.expectEqual(4, d.rows);
    try t.expectEqual(2, d.unique);
    const k = try p.key(a, &.{0});
    defer a.free(k);
    try t.expectEqual(-1, d.lookup(k));
    try t.expectEqual(0, try d.query(p, &.{1}));
    try t.expectEqual(0, d.lookup(k[0 .. k.len - 1]));
    const long = try std.mem.concat(a, u1, &.{ k, &.{1} });
    defer a.free(long);
    try t.expectEqual(0, d.lookup(long));
}

test "postorder dictionary sums a tied variable before taking the digit" {
    try t.checkAllAllocationFailures(t.allocator, checkTree, .{});
}

test "a uniform replicated leaf records its table once with the displacements" {
    const a = t.allocator;
    const row = [_]i8{ 1, 0, 0, -1 };
    const repeated = row ** 4;
    const u = Leaf{ .legs = 2, .copies = 4, .shifts = .{ 0, 3, 0, 0 }, .data = &row };
    var v = u;
    v.uniform = false;
    v.data = &repeated;
    var p = try (Tree{ .nodes = &.{try Tree.fromLeaf(u)} }).prepare(a, trial);
    defer p.deinit();
    var q = try (Tree{ .nodes = &.{try Tree.fromLeaf(v)} }).prepare(a, trial);
    defer q.deinit();
    try t.expectEqual(p.header.len + 3 * 6, q.header.len);
    const bits = [_]u1{ 0, 0, 1, 0, 0, 1, 0, 0 };
    try t.expectEqual(-1, try p.evaluate(a, &bits));
    try t.expectEqual(-1, try q.evaluate(a, &bits));
    try t.expectEqual(0, try p.evaluate(a, &.{ 0, 0, 1, 0, 0, 0, 1, 0 }));
    try t.expectError(error.DictionaryTooLarge, Dictionary.compile(a, &.{p}, space));
}

test "nonuniform signs, slices, XOR ordering and literal fields" {
    const a = t.allocator;
    const nodes = [_]Node{
        try Tree.fromLeaf(.{ .legs = 1, .copies = 2, .uniform = false, .data = &.{ -1, 0, 0, 1 } }),
        try Tree.fromLeaf(.{ .legs = 2, .data = &.{ 0, -1, 0, 0 } }),
        .{ .inputs = 2, .body = .{ .join = .{ .children = &.{
            .{ .root = 0, .fields = &.{.{ .source = .argument, .count = 2, .shift = 1 }} },
            .{ .root = 1, .fields = &.{ .{ .source = .zero }, .{ .source = .one } } },
        } } } },
    };
    var p = try (Tree{ .nodes = &nodes }).prepare(a, trial);
    defer p.deinit();
    var d = try Dictionary.compile(a, &.{p}, space);
    defer d.deinit();
    try t.expectEqual(1, try d.query(p, &.{ 1, 0 }));
    try t.expectEqual(0, try d.query(p, &.{ 0, 1 }));
}

test "duplicate subtrees, missing inputs, huge dimensions and excess work are rejected" {
    const a = t.allocator;
    var nodes = example_nodes;
    const tree = Tree{ .nodes = &nodes };
    var p = try tree.prepare(a, trial);
    defer p.deinit();
    var small = trial;
    small.key_bits = p.keyBits() - 1;
    try t.expectError(error.KeyTooLong, tree.prepare(a, small));
    small = trial;
    small.operations = p.cost() - 1;
    try t.expectError(error.OperationBudgetExceeded, tree.prepare(a, small));
    var cap = space;
    cap.vertices = p.header.len;
    try t.expectError(error.DictionaryTooLarge, Dictionary.compile(a, &.{p}, cap));
    nodes[3].body.join.children = &.{.{ .root = 2, .fields = &.{} }};
    try t.expectError(error.InvalidSlice, tree.prepare(a, trial));
    nodes[3].body.join.children = &.{ .{ .root = 2, .fields = &.{} }, .{ .root = 2, .fields = &.{} } };
    try t.expectError(error.InvalidTree, tree.prepare(a, trial));
    nodes[3].body.join.summed = @bitSizeOf(usize);
    try t.expectError(error.TooManyBoundBits, tree.prepare(a, trial));
    try t.expectError(error.InvalidLeaf, Tree.fromLeaf(.{ .copies = 3, .legs = 0, .data = &.{1} }));
    try t.expectError(error.InvalidDigit, Tree.fromLeaf(.{ .legs = 0, .data = &.{2} }));
}
