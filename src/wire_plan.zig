//! A constructive sufficient condition for the menu inequality of §5.10.
//! A bit can be transported through a path of equality wires. Different
//! demand bits must use disjoint supply edges. The intervening vertices
//! and even the two endpoints of a demand wire are allowed to coincide.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const layout = @import("layout.zig");
const T = @import("tensor.zig").Tensor(i64);
const Matrix = @import("matrix.zig").Matrix(i64);
const search = @import("template_search.zig");
pub const Edge = [2]usize;
pub const Problem = struct {
    sites: usize,
    demand: []const Edge,
    /// Repeated edges represent independent bits. An empty alternative
    /// gives the unit tensor, which can always be discarded.
    alternatives: []const []const Edge,
    pub fn validate(p: Problem) !void {
        if (p.sites == 0 or p.alternatives.len == 0) return error.EmptySet;
        for (p.demand) |e| try p.validateEdge(e);
        for (p.alternatives) |bundle| for (bundle) |e| try p.validateEdge(e);
    }
    fn validateEdge(p: Problem, e: Edge) !void {
        if (e[0] >= p.sites or e[1] >= p.sites) return error.InvalidIndex;
    }
    fn target(p: Problem, i: usize) Edge {
        return p.demand[i % p.demand.len];
    }
};
pub const Limits = struct {
    max_states: usize = 100000,
    /// Includes the number of demand and supply bits and the word length.
    max_size: usize = 8192,
};
pub const Hop = struct {
    edge: usize,
    reverse: bool,
    fn ends(h: Hop, edges: []const Edge) Edge {
        const e = edges[h.edge];
        return if (h.reverse) .{ e[1], e[0] } else e;
    }
};

/// The word selects the alternatives. Source indices are positions in
/// their concatenation. ends[i] is the exclusive end of demand path i.
pub const Plan = struct {
    allocator: A,
    word: []usize,
    source: []Edge,
    ends: []usize,
    hops: []Hop,
    visited: usize,

    pub fn deinit(p: *Plan) void {
        p.allocator.free(p.word);
        p.allocator.free(p.source);
        p.allocator.free(p.ends);
        p.allocator.free(p.hops);
        p.* = undefined;
    }
    pub fn path(p: Plan, i: usize) ![]const Hop {
        if (i >= p.ends.len) return error.InvalidIndex;
        const start = if (i == 0) 0 else p.ends[i - 1];
        if (p.ends[i] > p.hops.len or p.ends[i] < start) return error.InvalidPath;
        return p.hops[start..p.ends[i]];
    }
    fn validate(p: Plan, a: A, spec: Problem) ![]bool {
        try spec.validate();
        if (p.word.len == 0 or p.ends.len != try math.mul(usize, spec.demand.len, p.word.len)) return error.InvalidShape;
        var offset: usize = 0;
        for (p.word) |index| {
            if (index >= spec.alternatives.len) return error.InvalidIndex;
            const edges = spec.alternatives[index];
            if (edges.len > p.source.len - offset or !std.mem.eql(Edge, p.source[offset..][0..edges.len], edges)) return error.InvalidWord;
            offset += edges.len;
        }
        if (offset != p.source.len) return error.InvalidWord;
        const seen = try a.alloc(bool, p.source.len);
        errdefer a.free(seen);
        @memset(seen, false);
        var count: usize = 0;
        for (0..p.ends.len) |i| {
            const d = spec.target(i);
            var site = d[0];
            for (try p.path(i)) |h| {
                if (h.edge >= seen.len) return error.InvalidIndex;
                if (seen[h.edge]) return error.ReusedEdge;
                seen[h.edge] = true;
                const e = h.ends(p.source);
                if (e[0] != site) return error.InvalidPath;
                site = e[1];
                count += 1;
            }
            if (site != d[1]) return error.InvalidPath;
        }
        if (count != p.hops.len) return error.InvalidPath;
        return seen;
    }
    pub fn verify(p: Plan, a: A, spec: Problem) !void {
        a.free(try p.validate(a, spec));
    }

    /// Build all local matrices, including equalities between two pins
    /// at the same site. max_cells bounds the aggregate dense format size.
    pub fn dense(p: Plan, a: A, spec: Problem, max_cells: usize) !Dense {
        const used = try p.validate(a, spec);
        defer a.free(used);
        const width = math.cast(u32, p.word.len) orelse return error.Overflow;
        const demand = try a.alloc(Edge, p.ends.len);
        defer a.free(demand);
        for (demand, 0..) |*d, i| d.* = spec.target(i);
        const target_shape = try dimensions(a, spec.sites, demand);
        defer a.free(target_shape);
        const source_shape = try dimensions(a, spec.sites, p.source);
        defer a.free(source_shape);
        var cells = try math.add(usize, try layout.size(target_shape), try layout.size(source_shape));
        for (target_shape, source_shape) |r, c| cells = try math.add(usize, cells, try math.mul(usize, r, c));
        if (cells > max_cells) return error.CellLimit;
        var x = try tensor(a, target_shape, demand);
        errdefer x.deinit();
        var y = try tensor(a, source_shape, p.source);
        errdefer y.deinit();
        const local = try a.alloc(Matrix, spec.sites);
        var done: usize = 0;
        errdefer {
            for (local[0..done]) |*m| m.deinit();
            a.free(local);
        }
        for (local, 0..) |*m, site| {
            m.* = try Matrix.init(a, target_shape[site], source_shape[site]);
            done += 1;
            for (0..m.rows) |r| for (0..m.cols) |c| {
                if (try p.accept(demand, used, site, r, c)) m.set(r, c, 1);
            };
        }
        return .{ .demand = x, .source = y, .local = local, .width = width };
    }

    fn accept(p: Plan, demand: []const Edge, used: []const bool, site: usize, r: usize, c: usize) !bool {
        for (p.source, used, 0..) |e, active, i| {
            if (active) continue;
            for (e, 0..) |s, j| if (s == site and read(p.source, i, j, c) != 0) return false;
        }
        for (demand, 0..) |d, i| {
            var last = d[0];
            var bit: u1 = if (last == site) read(demand, i, 0, r) else 0;
            for (try p.path(i)) |h| {
                const port: usize = @intFromBool(h.reverse);
                if (last == site and bit != read(p.source, h.edge, port, c)) return false;
                last = p.source[h.edge][1 - port];
                if (last == site) bit = read(p.source, h.edge, 1 - port, c);
            }
            if (last == site and bit != read(demand, i, 1, r)) return false;
        }
        return true;
    }
};

pub const Dense = struct {
    demand: T,
    source: T,
    local: []Matrix,
    width: u32,
    pub fn deinit(d: *Dense) void {
        for (d.local) |*m| m.deinit();
        d.demand.allocator.free(d.local);
        d.demand.deinit();
        d.source.deinit();
        d.* = undefined;
    }
    pub fn row(d: Dense) search.Row {
        return .{ .source = d.source, .local = d.local, .width = d.width };
    }
    pub fn verify(d: Dense, a: A) !void {
        var image = try d.source.restrict(a, d.local);
        defer image.deinit();
        if (!image.eql(d.demand)) return error.InvalidRestriction;
    }
};

fn dimensions(a: A, sites: usize, edges: []const Edge) ![]usize {
    const dims = try a.alloc(usize, sites);
    errdefer a.free(dims);
    @memset(dims, 1);
    for (edges) |e| for (e) |s| {
        dims[s] = try math.mul(usize, dims[s], 2);
    };
    return dims;
}

fn read(edges: []const Edge, index: usize, port: usize, value: usize) u1 {
    const site = edges[index][port];
    var offset: usize = 0;
    for (edges[index], 0..) |s, j| if (j > port and s == site) {
        offset += 1;
    };
    for (edges[index + 1 ..]) |e| for (e) |s| if (s == site) {
        offset += 1;
    };
    return @truncate(value >> @intCast(offset));
}

fn tensor(a: A, dims: []const usize, edges: []const Edge) !T {
    var out = try T.init(a, dims);
    errdefer out.deinit();
    const coords = try a.alloc(usize, dims.len);
    defer a.free(coords);
    const n = try math.powi(usize, 2, edges.len);
    for (0..n) |bits| {
        @memset(coords, 0);
        for (edges, 0..) |e, j| {
            const bit = (bits >> @intCast(j)) & 1;
            for (e) |s| coords[s] = 2 * coords[s] + bit;
        }
        out.data[try layout.encode(dims, coords)] = 1;
    }
    return out;
}

const Frame = struct {
    request: usize,
    site: usize,
    length: usize,
    next: usize = 0,
};
fn advance(left: *usize) !void {
    if (left.* == 0) return error.StateLimit;
    left.* -= 1;
}

fn paths(a: A, spec: Problem, source: []const Edge, ends: []usize, hops: []Hop, left: *usize) !?usize {
    if (ends.len == 0) return 0;
    const stack = try a.alloc(Frame, try math.add(usize, try math.add(usize, ends.len, source.len), 1));
    defer a.free(stack);
    const used = try a.alloc(bool, source.len);
    defer a.free(used);
    @memset(used, false);
    stack[0] = .{ .request = 0, .site = spec.target(0)[0], .length = 0 };
    var depth: usize = 1;
    while (depth > 0) {
        try advance(left);
        const f = &stack[depth - 1];
        const d = spec.target(f.request);
        if (f.site == d[1] and f.next == 0) {
            f.next = source.len + 1;
            ends[f.request] = f.length;
            if (f.request + 1 == ends.len) return f.length;
            stack[depth] = .{ .request = f.request + 1, .site = spec.target(f.request + 1)[0], .length = f.length };
            depth += 1;
            continue;
        }
        if (f.next >= source.len) {
            depth -= 1;
            if (depth > 0 and f.length > stack[depth - 1].length) used[hops[f.length - 1].edge] = false;
            continue;
        }
        const i = f.next;
        f.next += 1;
        const e = source[i];
        if (used[i] or e[0] == e[1] or (e[0] != f.site and e[1] != f.site)) continue;
        const hop = Hop{ .edge = i, .reverse = e[1] == f.site };
        const to = hop.ends(source)[1];
        var cycle = false;
        var j = depth;
        while (j > 0 and stack[j - 1].request == f.request) {
            j -= 1;
            if (stack[j].site == to) {
                cycle = true;
                break;
            }
        }
        if (cycle) continue;
        hops[f.length] = hop;
        used[i] = true;
        stack[depth] = .{ .request = f.request, .site = to, .length = f.length + 1 };
        depth += 1;
    }
    return null;
}

/// Enumerate supply multiplicities without ordering duplicates. A shorter
/// word can be padded to exactly 'width' by fixing unused wires to zero.
/// Within each word the path search backtracks across all demand edges.
pub fn find(a: A, spec: Problem, width: u32, limits: Limits) !Plan {
    try spec.validate();
    if (width == 0) return error.InvalidParameter;
    const n = try math.mul(usize, spec.demand.len, width);
    if (width > limits.max_size or n > limits.max_size - width) return error.SizeLimit;
    const word = try a.alloc(usize, width);
    errdefer a.free(word);
    @memset(word, 0);
    const ends = try a.alloc(usize, n);
    errdefer a.free(ends);
    var src: std.ArrayList(Edge) = .empty;
    defer src.deinit(a);
    var left = limits.max_states;
    var skipped = false;
    while (true) {
        try advance(&left);
        src.clearRetainingCapacity();
        var fit = true;
        for (word) |idx| {
            const edges = spec.alternatives[idx];
            if (edges.len > limits.max_size - n - width - src.items.len) {
                fit = false;
                skipped = true;
                break;
            }
            try src.appendSlice(a, edges);
        }
        if (fit) {
            const hops = try a.alloc(Hop, src.items.len);
            defer a.free(hops);
            if (try paths(a, spec, src.items, ends, hops, &left)) |k| {
                const selected = try a.dupe(Hop, hops[0..k]);
                errdefer a.free(selected);
                return .{ .allocator = a, .word = word, .source = try src.toOwnedSlice(a), .ends = ends, .hops = selected, .visited = limits.max_states - left };
            }
        }
        var i = word.len;
        while (i > 0 and word[i - 1] == spec.alternatives.len - 1) i -= 1;
        if (i == 0) break;
        @memset(word[i - 1 ..], word[i - 1] + 1);
    }
    return if (skipped) error.SizeLimit else error.NoDisjointRouting;
}

fn twoWords(a: A) !void {
    const spec = Problem{ .sites = 3, .demand = &.{ .{ 0, 1 }, .{ 1, 2 } }, .alternatives = &.{
        &.{ .{ 1, 0 }, .{ 0, 1 } },
        &.{ .{ 2, 1 }, .{ 2, 1 } },
    } };
    var plan = try find(a, spec, 2, .{});
    defer plan.deinit();
    try plan.verify(a, spec);
    try std.testing.expectEqualSlices(usize, &.{ 0, 1 }, plan.word);
    var d = try plan.dense(a, spec, 1000);
    defer d.deinit();
    try d.verify(a);
    const b = @import("template.zig").Budget{ .width = 2, .low = 5, .high = 7, .extra = 4, .selector_bits = 0 };
    var proof = try search.solve(a, d.demand, &.{d.row()}, b, .{});
    defer proof.deinit();
    try proof.verify(a, d.demand, &.{d.row()}, b);
    try std.testing.expectEqualSlices(search.Term, &.{.{ .row = 0, .sign = 1, .exponent = 0 }}, proof.terms);
    try std.testing.expectEqual(0, proof.high.len + proof.low.len);
}

test "each alternative fails separately but a product of two realizes the powered demand" {
    try twoWords(std.testing.allocator);
    const a = std.testing.allocator;
    const spec = Problem{ .sites = 3, .demand = &.{ .{ 0, 1 }, .{ 1, 2 } }, .alternatives = &.{
        &.{ .{ 1, 0 }, .{ 0, 1 } },
        &.{ .{ 2, 1 }, .{ 2, 1 } },
    } };
    try std.testing.expectError(error.NoDisjointRouting, find(a, spec, 1, .{}));
    try std.testing.expectError(error.SizeLimit, find(a, spec, 2, .{ .max_size = 7 }));
    try std.testing.expectError(error.StateLimit, find(a, spec, 2, .{ .max_states = 1 }));
}

test "backtrack across previous paths, reverse hops, pin unused wires and realize coincident endpoints" {
    const a = std.testing.allocator;
    const spec = Problem{ .sites = 5, .demand = &.{ .{ 0, 2 }, .{ 1, 3 }, .{ 1, 1 } }, .alternatives = &.{
        &.{ .{ 0, 1 }, .{ 1, 2 }, .{ 0, 4 }, .{ 4, 2 }, .{ 0, 3 }, .{ 4, 4 } },
    } };
    var p = try find(a, spec, 1, .{});
    defer p.deinit();
    try p.verify(a, spec);
    try std.testing.expectEqual(2, p.hops[0].edge);
    try std.testing.expect(p.hops[2].reverse);
    try std.testing.expectEqual(0, (try p.path(2)).len);
    try std.testing.expectError(error.CellLimit, p.dense(a, spec, 64));
    var d = try p.dense(a, spec, 8192);
    defer d.deinit();
    try d.verify(a);
    p.hops[2].edge = p.hops[0].edge;
    try std.testing.expectError(error.ReusedEdge, p.verify(a, spec));
}

fn empty(a: A) !void {
    const spec = Problem{ .sites = 1, .demand = &.{.{ 0, 0 }}, .alternatives = &.{&.{}} };
    var p = try find(a, spec, 2, .{});
    defer p.deinit();
    try p.verify(a, spec);
    var d = try p.dense(a, spec, 64);
    defer d.deinit();
    try d.verify(a);
}

test "unit supply builds local diagonals and cleans up on allocation failure" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, empty, .{});
}

test "symbolic paths survive when the dense dimensions overflow" {
    const a = std.testing.allocator;
    const spec = Problem{ .sites = 2, .demand = &.{.{ 0, 1 }}, .alternatives = &.{&.{.{ 1, 0 }}} };
    var p = try find(a, spec, 128, .{});
    defer p.deinit();
    try p.verify(a, spec);
    try std.testing.expectEqual(128, p.hops.len);
    try std.testing.expectError(error.Overflow, p.dense(a, spec, 10000));
}

fn printEdge(w: *std.Io.Writer, e: Edge, comma: bool) !void {
    if (comma) try w.writeByte(',');
    try w.print("({d},{d})", .{ e[0], e[1] });
}

fn printBundle(w: *std.Io.Writer, edges: []const Edge) !void {
    try w.writeByte('[');
    for (edges, 0..) |e, i| try printEdge(w, e, i != 0);
    try w.writeByte(']');
}

/// Write declarations for a file importing AtgCheck.WirePlan. The kernel
/// checks each path and the multiplicity of each undirected edge. A numeric
/// namespace suffix lets several certificates coexist in the same file.
pub fn emitLean(a: A, w: *std.Io.Writer, spec: Problem, p: Plan, serial: usize) !void {
    const used = try p.validate(a, spec);
    defer a.free(used);
    try w.print("\nnamespace Routed{d}\nopen AtgCheck.Transport\nopen OAI.NumberTheory.Transcendence.TensorRate (Point)\nabbrev Site := Fin {d}\ndef demand : Bundle Site := ", .{ serial, spec.sites });
    try printBundle(w, spec.demand);
    try w.writeAll("\ndef word : List (Bundle Site) := [");
    for (p.word, 0..) |j, i| {
        if (i != 0) try w.writeByte(',');
        try printBundle(w, spec.alternatives[j]);
    }
    try w.writeAll("]\ndef paths : List (Bundle Site) := [");
    for (0..p.ends.len) |i| {
        if (i != 0) try w.writeByte(',');
        try w.writeByte('[');
        for (try p.path(i), 0..) |h, j| try printEdge(w, h.ends(p.source), j != 0);
        try w.writeByte(']');
    }
    try w.writeAll("]\ndef spare : Bundle Site := [");
    var comma = false;
    for (used, p.source) |is_used, e| {
        if (is_used) continue;
        try printEdge(w, e, comma);
        comma = true;
    }
    try w.writeAll(
        \\]
        \\theorem checked : valid demand word paths spare := by
        \\  unfold valid
        \\  decide +kernel
        \\theorem restriction (K : Type) [Field K] :
        \\    (pack K word.flatten).Res (pack K demand ^ word.length) :=
        \\  AtgCheck.Transport.restrict K checked
        \\theorem prices {K : Type} [Field K] (φ : Point K Site) :
        \\    ∃ y ∈ word, φ (pack K demand) ≤ φ (pack K y) :=
        \\  AtgCheck.Transport.spectral checked φ
        \\#print axioms prices
        \\
    );
    try w.print("end Routed{d}\n", .{serial});
}
