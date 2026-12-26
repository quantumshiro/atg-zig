//! Finite tensor networks. Each variable denotes one shared index. Sites of
//! local tensors are listed explicitly, including repeated indices (traces).
//! Both a literal sum and a variable-elimination contraction are available.
const std = @import("std");
const wide = @import("wide.zig");
const alg = @import("algebra.zig");
const layout = @import("layout.zig");
const Tensor = @import("tensor.zig").Tensor;
const math = std.math;
const Allocator = std.mem.Allocator;

pub fn Factor(comptime K: type) type {
    return struct {
        variables: []const usize,
        data: []const K,
        fn read(f: @This(), dims: []const usize, assignment: []const usize) K {
            var i: usize = 0;
            for (f.variables) |j| i = i * dims[j] + assignment[j];
            return f.data[i];
        }
    };
}

pub const Elimination = struct {
    variable: usize,
    inputs: usize,
    entries: usize,
    additions: u128,
    multiplications: u128,
};

pub fn Network(comptime K: type) type {
    const R = alg.Ops(K);
    const F = Factor(K);
    const allocating = K == wide.Sum;
    const Result = if (allocating) wide.Tensor else Tensor(K);
    const Ring = struct {
        fn one(a: Allocator) !K {
            if (allocating) return K.fromAtom(a, .{ .m = 1, .exp = 0 });
            return R.one;
        }
        fn isZero(x: K) bool {
            if (allocating) return x.signum() == 0;
            return R.eql(x, R.zero);
        }
        fn product(a: Allocator, x: *K, y: K) !void {
            if (allocating) {
                const v = try x.mul(a, y);
                x.deinit(a);
                x.* = v;
            } else x.* = try R.mul(x.*, y);
        }
        fn accumulate(a: Allocator, x: *K, y: K) !void {
            if (allocating) return x.append(a, y, false);
            x.* = try R.add(x.*, y);
        }
        fn release(a: Allocator, entries: []const K) void {
            if (allocating) for (entries) |v| {
                var tmp = v;
                tmp.deinit(a);
            };
        }
    };
    const Item = struct {
        factor: F,
        owned: bool = false,
        fn deinit(it: @This(), a: Allocator) void {
            if (it.owned) {
                a.free(it.factor.variables);
                Ring.release(a, it.factor.data);
                a.free(it.factor.data);
            }
        }
    };
    return struct {
        const Self = @This();
        dims: []const usize,
        factors: []const F,
        outputs: []const usize,

        pub fn validate(net: Self) !void {
            try layout.checkSet(net.dims.len, net.outputs);
            for (net.dims) |d| if (d == 0) return error.InvalidDimension;
            for (net.factors) |f| {
                var size: usize = 1;
                for (f.variables) |j| {
                    if (j >= net.dims.len) return error.InvalidIndex;
                    size = try math.mul(usize, size, net.dims[j]);
                }
                if (size != f.data.len) return error.InvalidShape;
            }
        }
        fn output(net: Self, a: Allocator) !Result {
            const dims = try a.alloc(usize, net.outputs.len);
            defer a.free(dims);
            for (dims, net.outputs) |*d, j| d.* = net.dims[j];
            return Result.init(a, dims);
        }

        /// Reference sum over every global assignment. Useful as a second
        /// implementation for checking small networks.
        pub fn enumerate(net: Self, a: Allocator) !Result {
            try net.validate();
            const count = try layout.size(net.dims);
            const x = try a.alloc(usize, net.dims.len);
            defer a.free(x);
            var result = try net.output(a);
            errdefer result.deinit();
            for (0..count) |i| {
                try layout.decode(net.dims, i, x);
                var term = try Ring.one(a);
                defer if (allocating) term.deinit(a);
                for (net.factors) |f| {
                    try Ring.product(a, &term, f.read(net.dims, x));
                    if (Ring.isZero(term)) break;
                }
                var pos: usize = 0;
                for (net.outputs) |j| pos = pos * net.dims[j] + x[j];
                try Ring.accumulate(a, &result.data[pos], term);
            }
            return result;
        }

        /// Mark the union of all scopes in the bucket for j. Logarithmic cost
        /// avoids overflow even when the full entry count is not representable.
        fn mark(net: Self, items: []const Item, j: usize, used: []bool) f64 {
            @memset(used, false);
            for (items) |it| {
                if (!layout.contains(it.factor.variables, j)) continue;
                for (it.factor.variables) |k| used[k] = true;
            }
            used[j] = false;
            var cost: f64 = 0;
            for (used, net.dims) |present, d| {
                if (present) cost += @log2(@as(f64, @floatFromInt(d)));
            }
            return cost;
        }

        fn eliminate(net: Self, a: Allocator, items: *std.ArrayList(Item), j: usize, used: []bool, x: []usize) !void {
            _ = net.mark(items.items, j, used);
            var count: usize = 0;
            var volume: usize = 1;
            for (used, net.dims) |keep, d| {
                if (keep) {
                    count += 1;
                    volume = try math.mul(usize, volume, d);
                }
            }
            const ids = try a.alloc(usize, count);
            errdefer a.free(ids);
            const data = try a.alloc(K, volume);
            errdefer a.free(data);
            if (allocating) @memset(data, .{});
            errdefer Ring.release(a, data);
            var cursor: usize = 0;
            for (used, 0..) |keep, i| {
                if (keep) {
                    ids[cursor] = i;
                    cursor += 1;
                }
            }
            var start = items.items.len;
            var k: usize = 0;
            while (k < start) {
                if (layout.contains(items.items[k].factor.variables, j)) {
                    start -= 1;
                    std.mem.swap(Item, &items.items[k], &items.items[start]);
                } else k += 1;
            }
            for (data, 0..) |*out, p| {
                var flat = p;
                var i = ids.len;
                while (i > 0) {
                    i -= 1;
                    const v = ids[i];
                    x[v] = flat % net.dims[v];
                    flat /= net.dims[v];
                }
                out.* = if (allocating) .{} else R.zero;
                for (0..net.dims[j]) |symbol| {
                    x[j] = symbol;
                    var prod = try Ring.one(a);
                    defer if (allocating) prod.deinit(a);
                    for (items.items[start..]) |it| {
                        try Ring.product(a, &prod, it.factor.read(net.dims, x));
                        if (Ring.isZero(prod)) break;
                    }
                    try Ring.accumulate(a, out, prod);
                }
            }
            for (items.items[start..]) |it| it.deinit(a);
            items.shrinkRetainingCapacity(start);
            try items.append(a, .{ .owned = true, .factor = .{ .variables = ids, .data = data } });
        }

        fn choose(net: Self, items: []const Item, done: []const bool, used: []bool) ?usize {
            var next: ?usize = null;
            var best = math.inf(f64);
            for (done, 0..) |skip, i| {
                if (skip) continue;
                const cost = net.mark(items, i, used);
                if (cost < best) {
                    next = i;
                    best = cost;
                }
            }
            return next;
        }

        pub const Stage = Elimination;
        pub const Plan = struct {
            allocator: Allocator,
            stages: []const Stage,
            output_entries: usize,
            final_multiplications: u128,
            operations: u128,
            pub fn deinit(self: *Plan) void {
                self.allocator.free(self.stages);
                self.* = undefined;
            }
        };

        /// Simulate the same bucket updates as contract using scopes only.
        /// Counts scalar operations, including the final product and ignoring
        /// early exits on zero. No intermediate coefficient tables are built.
        pub fn plan(net: Self, a: Allocator) !Plan {
            try net.validate();
            var arena = std.heap.ArenaAllocator.init(a);
            defer arena.deinit();
            const tmp = arena.allocator();
            const stages = try a.alloc(Stage, net.dims.len - net.outputs.len);
            errdefer a.free(stages);
            const used = try tmp.alloc(bool, net.dims.len);
            const done = try layout.mask(tmp, net.dims.len, net.outputs);
            var items: std.ArrayList(Item) = .empty;
            for (net.factors) |f| try items.append(tmp, .{ .factor = f });
            var ops: u128 = 0;
            for (stages) |*s| {
                const j = net.choose(items.items, done, used).?;
                done[j] = true;
                _ = net.mark(items.items, j, used);
                var entries: usize = 1;
                var ids: std.ArrayList(usize) = .empty;
                for (used, 0..) |keep, i| if (keep) {
                    try ids.append(tmp, i);
                    entries = try math.mul(usize, entries, net.dims[i]);
                };
                const before = items.items.len;
                var i: usize = 0;
                while (i < items.items.len) {
                    if (layout.contains(items.items[i].factor.variables, j)) {
                        _ = items.swapRemove(i);
                    } else i += 1;
                }
                const inputs = before - items.items.len;
                const adds = try math.mul(u128, entries, net.dims[j]);
                const muls = try math.mul(u128, adds, inputs);
                s.* = .{ .variable = j, .inputs = inputs, .entries = entries, .additions = adds, .multiplications = muls };
                ops = try math.add(u128, ops, try math.add(u128, adds, muls));
                try items.append(tmp, .{ .factor = .{ .variables = ids.items, .data = &.{} } });
            }
            var volume: usize = 1;
            for (net.outputs) |i| volume = try math.mul(usize, volume, net.dims[i]);
            const final = try math.mul(u128, volume, items.items.len);
            return .{ .allocator = a, .stages = stages, .output_entries = volume, .final_multiplications = final, .operations = try math.add(u128, ops, final) };
        }

        /// Reuse this network's elimination plan with owned multiprecision
        /// dyadics. The operation budget counts scalar operations, as in plan.
        pub fn contractWide(net: Self, a: Allocator, max_ops: u128) !wide.Tensor {
            var remaining = max_ops;
            return net.contractWideBudget(a, &remaining);
        }

        /// Charge a shared budget only on success. The unit is a scalar
        /// addition or multiplication, independent of the operand sizes.
        pub fn contractWideBudget(net: Self, a: Allocator, remaining: *u128) !wide.Tensor {
            var sequence = try net.plan(a);
            defer sequence.deinit();
            if (sequence.operations > remaining.*) return error.OperationBudgetExceeded;
            if (allocating) {
                const result = try net.execute(a, sequence.stages);
                remaining.* -= sequence.operations;
                return result;
            }
            const factors = try a.alloc(Factor(wide.Sum), net.factors.len);
            defer a.free(factors);
            var done: usize = 0;
            defer for (factors[0..done]) |f| {
                for (f.data) |value| {
                    var ownedValue = value;
                    ownedValue.deinit(a);
                }
                a.free(f.data);
            };
            for (net.factors, factors) |f, *converted| {
                const entries = try a.alloc(wide.Sum, f.data.len);
                @memset(entries, .{});
                converted.* = .{ .variables = f.variables, .data = entries };
                done += 1;
                for (entries, f.data) |*dst, src| {
                    dst.* = if (K == alg.Dyadic or K == wide.Atom)
                        try wide.Sum.fromAtom(a, .{ .m = src.m, .exp = src.exp })
                    else if (@typeInfo(K) == .int)
                        try wide.Sum.fromInt(a, src)
                    else
                        @compileError("contractWide accepts integers and dyadics");
                }
            }
            const lifted = Network(wide.Sum){ .dims = net.dims, .outputs = net.outputs, .factors = factors };
            const result = try lifted.execute(a, sequence.stages);
            remaining.* -= sequence.operations;
            return result;
        }

        pub fn contractLimited(net: Self, a: Allocator, max_ops: u128) !Result {
            var sequence = try net.plan(a);
            defer sequence.deinit();
            if (sequence.operations > max_ops) return error.OperationBudgetExceeded;
            return net.execute(a, sequence.stages);
        }

        /// Contract one internal variable at a time, selecting the smallest
        /// output bucket first. Unused internal variables contribute their size.
        pub fn contract(net: Self, a: Allocator) !Result {
            return net.execute(a, null);
        }

        fn execute(net: Self, a: Allocator, stages: ?[]const Stage) !Result {
            try net.validate();
            var items: std.ArrayList(Item) = .empty;
            defer {
                for (items.items) |it| it.deinit(a);
                items.deinit(a);
            }
            for (net.factors) |f| try items.append(a, .{ .factor = f });
            const used = try a.alloc(bool, net.dims.len);
            defer a.free(used);
            const done = try layout.mask(a, net.dims.len, net.outputs);
            defer a.free(done);
            const x = try a.alloc(usize, net.dims.len);
            defer a.free(x);
            var round: usize = 0;
            while (round < net.dims.len - net.outputs.len) : (round += 1) {
                const j = if (stages) |seq| seq[round].variable else net.choose(items.items, done, used).?;
                try net.eliminate(a, &items, j, used, x);
                done[j] = true;
            }
            var out = try net.output(a);
            errdefer out.deinit();
            const c = try a.alloc(usize, net.outputs.len);
            defer a.free(c);
            for (out.data, 0..) |*value, i| {
                try layout.decode(out.dims, i, c);
                for (net.outputs, c) |k, v| x[k] = v;
                value.* = try Ring.one(a);
                for (items.items) |it| try Ring.product(a, value, it.factor.read(net.dims, x));
            }
            return out;
        }
    };
}

fn exampleNetwork(a: Allocator) !void {
    const net = Network(i64){ .dims = &.{ 2, 2, 2, 3, 2 }, .outputs = &.{ 2, 0 }, .factors = &.{
        .{ .variables = &.{ 0, 1 }, .data = &.{ 1, 2, -1, 0 } },
        .{ .variables = &.{ 1, 2 }, .data = &.{ 1, 1, 3, -2 } },
        .{ .variables = &.{ 1, 4, 4 }, .data = &.{ 1, 2, 3, 4, -1, 1, 1, 1 } },
    } };
    var fast = try net.contract(a);
    defer fast.deinit();
    var slow = try net.enumerate(a);
    defer slow.deinit();
    try std.testing.expect(fast.eql(slow));
    try std.testing.expectEqualSlices(i64, &.{ 15, -15, 15, -15 }, fast.data);
}
test "explicit network sum, repeated traces, free variables, every allocation failure" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, exampleNetwork, .{});
}
test "a 70-variable chain contracts without forming an ambient array" {
    const a = std.testing.allocator;
    var scopes: [69][2]usize = undefined;
    var factors: [69]Factor(i64) = undefined;
    for (&scopes, &factors, 0..) |*s, *f, i| {
        s.* = .{ i, i + 1 };
        f.* = .{ .variables = s, .data = &.{ 1, 0, 0, 1 } };
    }
    const net = Network(i64){ .dims = &([_]usize{2} ** 70), .outputs = &.{ 0, 69 }, .factors = &factors };
    var result = try net.contract(a);
    defer result.deinit();
    try std.testing.expectEqualSlices(i64, &.{ 1, 0, 0, 1 }, result.data);
}

test "symbolic elimination budget includes traces, free indices and output" {
    const t = std.testing;
    const a = t.allocator;
    const net = Network(i64){ .dims = &.{ 3, 2, 4 }, .outputs = &.{1}, .factors = &.{
        .{ .variables = &.{ 0, 1 }, .data = &.{ 1, 2, 3, 4, 5, 6 } },
        .{ .variables = &.{ 0, 0 }, .data = &.{ -1, 0, 0, 0, 1, 0, 0, 0, 1 } },
    } };
    var sequence = try net.plan(a);
    defer sequence.deinit();
    try t.expectEqual(2, sequence.stages.len);
    try t.expectEqual(2, sequence.stages[0].variable);
    try t.expectEqual(4, sequence.stages[0].additions);
    try t.expectEqual(12, sequence.stages[1].multiplications);
    try t.expectEqual(4, sequence.final_multiplications);
    try t.expectEqual(26, sequence.operations);
    try t.expectError(error.OperationBudgetExceeded, net.contractLimited(a, 25));
    var actual = try net.contractLimited(a, 26);
    defer actual.deinit();
    var expected = try net.enumerate(a);
    defer expected.deinit();
    try t.expect(actual.eql(expected));
}

test "no stages and no factors still materialize the output" {
    const a = std.testing.allocator;
    const net = Network(i64){ .dims = &.{ 2, 3 }, .outputs = &.{ 1, 0 }, .factors = &.{} };
    var sequence = try net.plan(a);
    defer sequence.deinit();
    try std.testing.expectEqual(6, sequence.output_entries);
    var ones = try net.contractLimited(a, 0);
    defer ones.deinit();
    try std.testing.expectEqualSlices(i64, &.{ 1, 1, 1, 1, 1, 1 }, ones.data);
}

fn wideNetwork(a: Allocator) !void {
    const e = 1_000_000_000_000;
    const factors = [_]Factor(wide.Atom){
        .{ .variables = &.{0}, .data = &.{ .{ .m = -3, .exp = e }, .{ .m = 5, .exp = -e } } },
        .{ .variables = &.{ 0, 1 }, .data = &.{ .{ .m = 7, .exp = -e }, .{ .m = 1, .exp = e }, .{ .m = 4, .exp = e }, .{ .m = 3, .exp = -e } } },
    };
    const net = Network(wide.Atom){ .dims = &.{ 2, 2 }, .outputs = &.{1}, .factors = &factors };
    var result = try net.contractWide(a, 100);
    defer result.deinit();
    const x = try result.get(&.{0});
    try std.testing.expect((try x.toDyadic()).eql(try alg.Dyadic.init(-1, 0)));
    try std.testing.expectEqual(-2 * e, result.data[1].valuation().?);
    try std.testing.expect(try result.data[1].nearZero(a, e));
}

test "contract wide dyadics, with all allocation failures" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, wideNetwork, .{});
}

test "wide product of bounded integers survives a 253-bit intermediate" {
    const a = std.testing.allocator;
    const n = @as(i128, 1) << 126;
    const net = Network(i128){ .dims = &.{2}, .outputs = &.{}, .factors = &.{
        .{ .variables = &.{0}, .data = &.{ n + 1, n } },
        .{ .variables = &.{0}, .data = &.{ n - 1, -n } },
    } };
    try std.testing.expectError(error.Overflow, net.contract(a));
    try std.testing.expectError(error.OperationBudgetExceeded, net.contractWide(a, 2));
    var result = try net.contractWide(a, 7);
    defer result.deinit();
    try std.testing.expectEqual(-1, (try result.data[0].toDyadic()).m);
    var left = try wide.Sum.fromAtom(a, .{ .m = 3, .exp = 0 });
    defer left.deinit(a);
    var right = try left.pow(a, 120);
    defer right.deinit(a);
    const factors = [_]Factor(wide.Sum){.{ .variables = &.{0}, .data = &.{ left, right } }};
    const lifted = Network(wide.Sum){ .dims = &.{2}, .outputs = &.{}, .factors = &factors };
    var slow = try lifted.enumerate(a);
    defer slow.deinit();
    var fast = try lifted.contract(a);
    defer fast.deinit();
    try std.testing.expect(try slow.eql(fast));
    try std.testing.expectError(error.Overflow, fast.data[0].toDyadic());
}
