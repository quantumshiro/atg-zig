//! A full finite check of the self-application bridge. Enumerate the
//! two-copy word w itself, including every invalid assignment. Compare
//! this original network with the independent contraction that enumerates
//! hidden graph variables and constructs only their canonical words.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const model = @import("feedback_plan.zig");
const execution = @import("feedback_execution.zig");
const projection = @import("feedback_projection.zig");
const workers = @import("feedback_workers.zig");
const jobs = @import("feedback_jobs.zig");
const side = @import("feedback_side.zig");
const controller = @import("controller.zig");
const Sum = @import("wide.zig").Sum;
const change = @import("stage_descent_change.zig");

pub const Limits = struct {
    normal: execution.Limits = .{},
    /// All 4^E positions times 2^ℓ active words, summed over selectors.
    entries: usize = 1_000_000,
    /// The same charge repeated once per accepted old pair.
    visits: u128 = 1_000_000,
};

fn permute(x: usize, order: []const usize, q: usize) usize {
    const mask = (@as(usize, 1) << @intCast(2 * q)) - 1;
    var y: usize = 0;
    for (order) |j| y = (y << @intCast(2 * q)) | ((x >> @intCast(2 * q * (order.len - j - 1))) & mask);
    return y;
}

pub const Observation = struct {
    arena: std.heap.ArenaAllocator,
    layout: jobs.Layout,
    branches: []projection.Branch,
    original: []Sum,
    z: []Sum,
    visits: u128,

    pub fn deinit(c: *Observation) void {
        c.arena.deinit();
        c.* = undefined;
    }

    pub fn verify(c: Observation, a: A, h: jobs.Hardware, m: model.Model, r: execution.Report, b: Limits) !void {
        var d = try observe(a, h, m, r, b);
        defer d.deinit();
        if (!std.meta.eql(c.layout, d.layout) or c.visits != d.visits or c.branches.len != d.branches.len or
            !try change.equal(a, c.original, d.original) or !try change.equal(a, c.z, d.z)) return error.InvalidObservation;
        for (c.branches, d.branches) |v, w| if (!std.mem.eql(usize, v.slice, w.slice) or
            !std.mem.eql(usize, v.order, w.order)) return error.InvalidObservation;
    }

    /// Link all actually executed slices to the accelerator of §14.
    /// The graph is checked for each old pair separately.
    pub fn compare(c: Observation, a: A, m: model.Model, f: projection.Family, b: model.Limits) !projection.Result {
        if (!try change.equal(a, c.original, f.original)) return error.UnrelatedController;
        var p = try projection.project(a, m, f, c.branches, .{ .model = b, .axes = c.layout.axes, .quantum = c.layout.channels.quantum, .lambda = c.layout.channels.lambda });
        errdefer p.deinit();
        if (!try change.equal(a, c.z, p.z)) return error.UnrelatedController;
        return p;
    }
};

pub fn observe(a: A, h: jobs.Hardware, m: model.Model, r: execution.Report, b: Limits) !Observation {
    const shape = try h.layout.shape();
    const c = h.layout.channels;
    const count = try m.coordinates();
    const v = b.normal;
    if (m.rails != shape.rails or m.source.len != v.source_length) return error.InvalidShape;
    const source = try controller.sourceImage(m.source, v.source_width);
    if (!r.stats.self_applied or !std.meta.eql(source, controller.image())) return error.InvalidSelfImage;
    try m.check(a, v.model);
    try r.identity(a, m.rails);
    try r.comparison.verify(a, m, v.model);
    if (m.catalog.selectors.len != 1 + r.comparison.stats.kept) return error.InvalidSelectorSet;
    var advice = try execution.Advice.init(a, m);
    defer advice.deinit();
    var template = try side.Template.init(a, m.catalog, v.source_length);
    defer template.deinit();
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    const mem = arena.allocator();
    const labels = try mem.alloc(projection.Branch, m.catalog.selectors.len);
    const seen = try mem.alloc(bool, m.settings.len + 1);
    @memset(seen, false);
    const z = try change.zeros(mem, count);
    var original: std.ArrayList(Sum) = .empty;
    const ends = try mem.alloc([2]u1, m.rails);
    var remaining = b.visits;
    for (m.catalog.selectors, labels) |label, *branch| {
        const chosen = try advice.load(a, m, source, label.word);
        const slot = if (chosen.id) |i| i + 1 else 0;
        if (seen[slot]) return error.InvalidSelectorSet;
        seen[slot] = true;
        const base = original.items.len;
        const order = try mem.alloc(usize, shape.intervals);
        if (chosen.id) |id| {
            const s = m.settings[id];
            if (s.exponent != label.exponent) return error.InvalidExponent;
            const image = try controller.sourceBits(a, chosen.source, v.source_width, v.source_length);
            defer a.free(image);
            var session = try template.start(a, image, s.key.old);
            defer session.deinit();
            const device = session.device();
            var p = try workers.Plan.compile(a, h, s.task, device, v.workers);
            defer p.deinit();
            try p.verify(a, h, s.task, device, v.workers);
            const ell = p.assignment.messages.active;
            if (ell >= @bitSizeOf(usize) - 2 * m.rails) return error.ObservationLimit;
            const words = @as(usize, 1) << @intCast(ell);
            if (words * count > b.entries - base) return error.ObservationLimit;
            const slices = try mem.alloc(usize, words);
            for (slices, 0..) |*w, i| w.* = base / count + i;
            for (p.routing.wires, 0..) |wire, axis| {
                const offset = axis * shape.per_axis;
                for (wire.order, 0..) |x, j| order[offset + j] = offset + x;
            }
            branch.* = .{ .order = order, .slice = slices };
            try original.appendNTimes(mem, .{}, words * count);
            for (r.comparison.index.at(s.key.old)) |old| {
                var receipt = try session.issue(a, old.old, v.workers.trace);
                defer receipt.deinit();
                try session.verify(a, old.old, v.workers.trace, receipt);
                const guesses = try session.guesses(a, old.old);
                defer a.free(guesses);
                const spectrum = try p.spectrum(a, device, guesses, receipt, &remaining);
                defer a.free(spectrum);
                if (spectrum.len != count * words) return error.InvalidCount;
                for (spectrum, 0..) |sign, i| {
                    if (sign == 0) continue;
                    const y = permute(i % count, order, c.quantum);
                    try original.items[base + i / count * count + y].add(mem, .{ .m = sign, .exp = 0 }, false);
                }
            }
        } else {
            if (label.exponent != 0) return error.InvalidExponent;
            if (count > b.entries - base or count > remaining) return error.ObservationLimit;
            remaining -= count;
            const slices = try mem.alloc(usize, 1);
            slices[0] = base / count;
            const dest = try mem.alloc(usize, shape.per_axis);
            for (dest, 0..) |*x, i| x.* = i / (h.layout.p / c.quantum);
            var identity_path = try h.wire.configure(a, dest);
            defer identity_path.deinit();
            for (0..h.layout.axes) |axis| for (identity_path.order, 0..) |x, j| {
                order[axis * shape.per_axis + j] = axis * shape.per_axis + x;
            };
            branch.* = .{ .order = order, .slice = slices };
            try original.appendNTimes(mem, .{}, count);
            for (0..count) |x| {
                workers.decodeRails(x, ends);
                const value = try workers.identity(a, h, ends, v.workers.kernel);
                try original.items[base + permute(x, order, c.quantum)].add(mem, .{ .m = value, .exp = 0 }, false);
            }
        }
        for (0..count) |x| {
            const y = permute(x, order, c.quantum);
            for (branch.slice) |u| try z[x].appendShifted(mem, original.items[u * count + y], label.exponent, false);
        }
    }
    if (!try change.equal(a, z, r.z)) return error.InvalidObservation;
    return .{ .arena = arena, .layout = h.layout, .branches = labels, .original = original.items, .z = z, .visits = b.visits - remaining };
}

test "full active-word enumeration recovers canonical hidden execution at each rail" {
    const t = std.testing;
    const a = t.allocator;
    const pg = @import("program.zig");
    const source = try controller.sourceBits(a, controller.image(), 5, 256);
    defer a.free(source);
    const labels = [_]side.Label{ .{ .word = .{ .length = 1, .value = 0 }, .exponent = 0 }, .{ .word = .{ .length = 1, .value = 1 }, .exponent = 0 } };
    const theta = [_]side.Label{.{ .word = .{ .length = 0, .value = 0 }, .exponent = 0 }};
    const catalog = side.Catalog{ .selectors = &labels, .descriptors = &theta, .width = 1, .pins = &.{ .{ .literal = 0 }, .{ .literal = 1 } } };
    const graph = pg.Program{ .bits = 3, .pins = &.{ 0, 1, 2 }, .gates = &.{ .equal(0, 1), .pin(2, 1) } };
    const m = model.Model{ .rails = 1, .catalog = catalog, .source = source, .graph = graph, .settings = &.{.{ .key = .{ .old = 0 }, .exponent = 0, .task = graph }} };
    const layout = jobs.Layout{ .axes = 1, .p = 1, .intervals = 1, .channels = .{ .factors = 1, .quantum = 1, .lambda = 8, .per_factor = 16 } };
    var h = try jobs.Hardware.init(a, layout, .{});
    defer h.deinit();
    var r = try execution.self(a, h, m, .{});
    defer r.deinit();
    var x = try observe(a, h, m, r, .{});
    defer x.deinit();
    try t.expectEqual(1, x.branches[0].slice.len);
    try t.expectEqual(16, x.branches[1].slice.len);
    try t.expectEqual(132, x.visits);
    try x.verify(a, h, m, r, .{});
    try t.expectError(error.ObservationLimit, observe(a, h, m, r, .{ .entries = 4 }));
    var memory = std.heap.ArenaAllocator.init(a);
    defer memory.deinit();
    const mem = memory.allocator();
    const target = try change.zeros(mem, x.original.len);
    const c = try change.zeros(mem, x.original.len);
    const zero = try change.zeros(mem, x.original.len);
    @memcpy(target[4..], x.original[4..]);
    @memcpy(c[0..4], x.original[0..4]);
    const family = projection.Family{ .original = x.original, .shortened = target, .settings = &.{target}, .difference = .{ .correction = c, .high = zero, .low = zero }, .denominator = 0 };
    var proof = try x.compare(a, m, family, .{});
    defer proof.deinit();
    var recovered = try projection.recover(a, 1, proof, r);
    defer recovered.deinit();
    try t.expectEqual(0, recovered.margin);
    try t.expectError(error.NoStrictSaving, proof.price.cheap());
}
