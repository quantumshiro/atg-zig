//! Lower dense ternary factors of arbitrary finite arity into the four-leg
//! leaf language of §10. The first argument is the most significant bit.
const std = @import("std");
const tree = @import("task_tree.zig");
const A = std.mem.Allocator;
const t = std.testing;

/// The allocator must be an arena. Every child, field and leaf row is
/// copied into it, including rows from earlier rounds of compression.
pub const Builder = struct {
    mem: A,
    nodes: std.ArrayList(tree.Node) = .empty,
    /// Preflight bound on the number of serialized nodes. The authoritative
    /// bit, scratch and evaluation limits are checked by Tree.prepare.
    max_nodes: usize = std.math.maxInt(usize),

    fn put(b: *Builder, node: tree.Node) !usize {
        const i = b.nodes.items.len;
        if (i >= b.max_nodes) return error.KeyTooLong;
        try b.nodes.append(b.mem, node);
        return i;
    }

    pub fn leaf(b: *Builder, l: tree.Leaf) !usize {
        var node = try tree.Tree.fromLeaf(l);
        node.body.leaf.data = try b.mem.dupe(i8, l.data);
        return b.put(node);
    }

    fn copyJoin(b: *Builder, width: usize, j: tree.Join, offset: usize) !usize {
        const children = try b.mem.dupe(tree.Child, j.children);
        for (children) |*child| {
            if (child.root >= b.nodes.items.len - offset) return error.InvalidTree;
            child.root += offset;
            child.fields = try b.mem.dupe(tree.Slice, child.fields);
        }
        var body = j;
        body.children = children;
        return b.put(.{ .inputs = width, .body = .{ .join = body } });
    }

    pub fn join(b: *Builder, width: usize, j: tree.Join) !usize {
        return b.copyJoin(width, j, 0);
    }

    /// Import a checked subtree, preserving the absolute postfix references.
    pub fn append(b: *Builder, recipe: tree.Prepared) !usize {
        const offset = b.nodes.items.len;
        errdefer b.nodes.shrinkRetainingCapacity(offset);
        if (recipe.tree.nodes.len == 0) return error.InvalidTree;
        for (recipe.tree.nodes) |node| {
            _ = switch (node.body) {
                .leaf => |l| try b.leaf(l),
                .join => |j| try b.copyJoin(node.inputs, j, offset),
            };
        }
        return b.nodes.items.len - 1;
    }

    fn branch(b: *Builder, n: usize, data: []const i8, side: u1) anyerror!usize {
        // z is the new enable bit. The guard enforces z = e AND x == side.
        const guard = try b.leaf(.{ .legs = 3, .data = if (side == 0)
            &.{ 1, 0, 1, 0, 0, 1, 1, 0 }
        else
            &.{ 1, 0, 1, 0, 1, 0, 0, 1 } });
        const child = try b.enabled(n - 1, data);
        return b.join(n + 1, .{ .summed = 1, .children = &.{
            .{ .root = guard, .fields = &.{ .{ .source = .argument, .count = 2 }, .{ .source = .bound } } },
            .{ .root = child, .fields = &.{ .{ .source = .bound }, .{ .source = .argument, .first = 2, .count = n - 1 } } },
        } });
    }

    fn enabled(b: *Builder, n: usize, data: []const i8) anyerror!usize {
        if (n <= 3) {
            var row: [16]i8 = @splat(1);
            @memcpy(row[data.len..][0..data.len], data);
            return b.leaf(.{ .legs = @intCast(n + 1), .data = row[0 .. 2 * data.len] });
        }
        const left = try b.branch(n, data[0 .. data.len / 2], 0);
        const right = try b.branch(n, data[data.len / 2 ..], 1);
        const both = [_]tree.Slice{.{ .source = .argument, .count = n + 1 }};
        return b.join(n + 1, .{ .children = &.{
            .{ .root = left, .fields = &both },
            .{ .root = right, .fields = &both },
        } });
    }

    /// Prepend an enable bit. With a false bit the value is one.
    pub fn masked(b: *Builder, n: usize, data: []const i8) !usize {
        const start = b.nodes.items.len;
        errdefer b.nodes.shrinkRetainingCapacity(start);
        if (n >= @bitSizeOf(usize) or data.len != @as(usize, 1) << @intCast(n)) return error.InvalidShape;
        return b.enabled(n, data);
    }

    pub fn table(b: *Builder, n: usize, data: []const i8) !usize {
        const start = b.nodes.items.len;
        errdefer b.nodes.shrinkRetainingCapacity(start);
        if (n >= @bitSizeOf(usize) or data.len != @as(usize, 1) << @intCast(n)) return error.InvalidShape;
        if (n <= 4) return b.leaf(.{ .legs = @intCast(n), .data = data });
        const child = try b.enabled(n, data);
        return b.join(n, .{ .children = &.{.{ .root = child, .fields = &.{
            .{ .source = .one }, .{ .source = .argument, .count = n },
        } }} });
    }

    pub fn finish(b: *Builder) !tree.Tree {
        return .{ .nodes = try b.nodes.toOwnedSlice(b.mem) };
    }
};

pub const Recipe = struct {
    arena: std.heap.ArenaAllocator,
    prepared: tree.Prepared,

    pub fn deinit(r: *Recipe) void {
        r.prepared.deinit();
        r.arena.deinit();
        r.* = undefined;
    }
};

/// Own the serialized tree and its validated execution plan. No part of
/// data is borrowed by the result.
pub fn compile(a: A, n: usize, data: []const i8, limits: tree.Limits) !Recipe {
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    var b = Builder{ .mem = arena.allocator(), .max_nodes = limits.key_bits };
    _ = try b.table(n, data);
    const plan = try (try b.finish()).prepare(a, limits);
    return .{ .arena = arena, .prepared = plan };
}

const standard = tree.Limits{ .operations = 1 << 30, .scratch_bits = 1 << 16, .key_bits = 1 << 18 };

test "table compilation preserves every signed row through eight input bits" {
    var row: [256]i8 = undefined;
    var seed = std.Random.DefaultPrng.init(5283);
    const rng = seed.random();
    for (0..9) |n| {
        const data = row[0 .. @as(usize, 1) << @intCast(n)];
        for (data) |*v| v.* = rng.intRangeAtMost(i8, -1, 1);
        var plan = try compile(t.allocator, n, data, standard);
        defer plan.deinit();
        var input: [8]u1 = undefined;
        for (data, 0..) |v, i| {
            for (input[0..n], 0..) |*x, j| x.* = @truncate(i >> @intCast(n - 1 - j));
            try t.expectEqual(v, try plan.prepared.evaluate(t.allocator, input[0..n]));
        }
    }
}

fn double(a: A) !void {
    var data: [32]i8 = @splat(1);
    data[17] = -1;
    data[21] = 0;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var b = Builder{ .mem = arena.allocator() };
    {
        var plan = try compile(a, 5, &data, standard);
        defer plan.deinit();
        const l = try b.append(plan.prepared);
        const r = try b.append(plan.prepared);
        _ = try b.join(6, .{ .children = &.{
            .{ .root = l, .fields = &.{.{ .source = .argument, .count = 5 }} },
            .{ .root = r, .fields = &.{.{ .source = .argument, .first = 1, .count = 5 }} },
        } });
    }
    @memset(&data, 0);
    var plan = try (try b.finish()).prepare(a, standard);
    defer plan.deinit();
    try t.expectEqual(-1, try plan.evaluate(a, &.{ 1, 0, 0, 0, 1, 0 }));
    try t.expectEqual(0, try plan.evaluate(a, &.{ 1, 0, 1, 0, 1, 0 }));
}

test "composed recipes retain no input buffers or old subtree references" {
    try t.checkAllAllocationFailures(t.allocator, double, .{});
}

test "table compiler rejects invalid dimensions, leaves and budgets" {
    const bad: [32]i8 = @splat(2);
    try t.expectError(error.InvalidDigit, compile(t.allocator, 5, &bad, standard));
    try t.expectError(error.InvalidShape, compile(t.allocator, 6, &bad, standard));
    try t.expectError(error.InvalidShape, compile(t.allocator, 64, &bad, standard));
    const data: [32]i8 = @splat(1);
    var lim = standard;
    lim.key_bits = 4;
    try t.expectError(error.KeyTooLong, compile(t.allocator, 5, &data, lim));
    lim = standard;
    lim.operations = 1;
    try t.expectError(error.OperationBudgetExceeded, compile(t.allocator, 5, &data, lim));
}
