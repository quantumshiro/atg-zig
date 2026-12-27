//! Assemble the signed word-machine program. Every query goes through
//! an indirect load from a checked, dense projection of the common trie.
//! Sequences of adjacent locations are extracted one word at a time.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const ram = @import("ram.zig");
const tasks = @import("tasks.zig");
const tree = tasks.tree;
const plan = @import("island_ram_plan.zig");
const Limits = plan.Limits;
const Statistics = plan.Statistics;

pub fn mask(bits: usize) u128 {
    if (bits == 0) return 0;
    return @as(u128, math.maxInt(u128)) >> @intCast(128 - bits);
}

pub fn words(n: usize, bits: u8) usize {
    return n / bits + @as(usize, @intFromBool(n % bits != 0));
}

pub fn pack(out: []u128, input: []const u1, bits: u8) !void {
    if (bits < 5 or bits > 128 or out.len != words(input.len, bits)) return error.InvalidShape;
    @memset(out, 0);
    for (input, 0..) |x, i| out[i / bits] |= @as(u128, x) << @intCast(bits - 1 - (i % bits));
}

pub const Branch = struct {
    /// PC at entry and run time including the setting guess, excluding
    /// the next block. Guesses are offsets in time, not addresses in code.
    start: usize,
    steps: usize,
    guesses: []const usize,
    traffic: usize,
    active: []const usize,
    invalid: []const u128,

    pub fn same(x: Branch, y: Branch) bool {
        return x.start == y.start and x.steps == y.steps and x.traffic == y.traffic and
            std.mem.eql(usize, x.guesses, y.guesses) and std.mem.eql(usize, x.active, y.active) and
            std.mem.eql(u128, x.invalid, y.invalid);
    }
};

pub const Menu = struct {
    width: usize,
    alternatives: []const Branch,
    peak: usize,
    /// Base after the initialized words, and reserved data words.
    offset: usize,
    workspace: usize,

    pub fn same(x: Menu, y: Menu) bool {
        if (x.width != y.width or x.peak != y.peak or x.offset != y.offset or x.workspace != y.workspace or
            x.alternatives.len != y.alternatives.len) return false;
        for (x.alternatives, y.alternatives) |u, v| if (!u.same(v)) return false;
        return true;
    }
};

pub const Image = struct {
    code: []const ram.Instruction,
    data: []const u128,
    capacity: usize,
    steps: usize,
    menus: []const Menu,
    stats: Statistics,
    bits: u8,

    /// Allocate the image in an arena. None of the compiled data borrow
    /// the plans, their original recipe trees, or the input dictionary.
    pub fn assemble(mem: A, a: A, blocks: []const plan.Block, d: tree.Dictionary, b: Limits) !Image {
        const stats = try plan.inspect(blocks, b);
        var s = Builder{ .a = a, .mem = mem, .d = d, .b = b, .u = stats };
        defer s.deinit();
        if (words(stats.pins, b.bits) > b.data) return error.DataLimit;
        try s.data.appendNTimes(a, 0, words(stats.pins, b.bits));
        const menus = try mem.alloc(Menu, blocks.len);
        var base: usize = 0;
        var steps: usize = 1;
        for (menus, blocks) |*out, x| {
            out.* = try s.menu(x, base);
            base += out.width;
            steps = try math.add(usize, steps, out.peak);
        }
        if (steps > b.steps) return error.StepLimit;
        try s.put(.accept, 0);
        const reject = s.pc();
        if (s.traps.items.len != 0) try s.put(.reject, 0);
        for (s.traps.items) |i| s.code.items[i].arg = reject;
        const initialized = s.data.items.len;
        for (s.relocations.items) |i| s.code.items[i].arg += initialized;
        const capacity = @max(1, try math.add(usize, initialized, s.workspace));
        if (capacity > b.capacity) return error.CapacityLimit;
        const top = mask(b.bits);
        if (2 * @as(u128, s.pc()) + capacity - 1 > top or 4 * @as(u128, steps) - 1 > top)
            return error.WordTooSmall;
        for (s.code.items) |op| if (op.arg > top) return error.WordTooSmall;
        return .{ .code = try mem.dupe(ram.Instruction, s.code.items), .data = try mem.dupe(u128, s.data.items), .bits = b.bits, .capacity = capacity, .steps = steps, .menus = menus, .stats = s.u };
    }

    pub fn same(x: Image, y: Image) bool {
        if (x.bits != y.bits or x.capacity != y.capacity or x.steps != y.steps or x.code.len != y.code.len or
            x.menus.len != y.menus.len or !std.meta.eql(x.stats, y.stats) or !std.mem.eql(u128, x.data, y.data))
            return false;
        for (x.code, y.code) |u, v| if (!std.meta.eql(u, v)) return false;
        for (x.menus, y.menus) |u, v| if (!u.same(v)) return false;
        return true;
    }
};

const Table = struct { base: usize, inputs: usize };

const Ref = union(enum) {
    external: usize,
    message: usize,
    fixed: u1,

    fn next(x: Ref, y: Ref, len: usize) bool {
        return switch (x) {
            .fixed => false,
            .message => |i| y == .message and y.message == i + len,
            .external => |i| y == .external and y.external == i + len,
        };
    }
    fn index(x: Ref) usize {
        return switch (x) {
            .external, .message => |i| i,
            .fixed => unreachable,
        };
    }
};

const Origin = struct {
    pins: []const plan.Source,
    base: usize,
    workspace: usize,

    fn resolve(o: Origin, x: tasks.Address) Ref {
        if (!x.open) return .{ .message = x.index };
        return switch (o.pins[x.index]) {
            .external => |i| .{ .external = o.base + i },
            .fixed => |i| .{ .fixed = i },
            .vacant => unreachable,
        };
    }
};

const Builder = struct {
    a: A,
    mem: A,
    d: tree.Dictionary,
    b: Limits,
    u: Statistics,
    code: std.ArrayList(ram.Instruction) = .empty,
    data: std.ArrayList(u128) = .empty,
    traps: std.ArrayList(usize) = .empty,
    relocations: std.ArrayList(usize) = .empty,
    tables: std.AutoHashMapUnmanaged(usize, Table) = .empty,
    constants: std.AutoHashMapUnmanaged(u128, usize) = .empty,
    workspace: usize = 0,

    fn deinit(s: *Builder) void {
        s.code.deinit(s.a);
        s.data.deinit(s.a);
        s.traps.deinit(s.a);
        s.relocations.deinit(s.a);
        s.tables.deinit(s.a);
        s.constants.deinit(s.a);
    }
    fn pc(s: *const Builder) usize {
        return s.code.items.len;
    }
    fn put(s: *Builder, op: ram.Op, arg: usize) !void {
        if (s.pc() == s.b.code) return error.CodeLimit;
        try s.code.append(s.a, .{ .op = op, .arg = arg });
    }
    fn local(s: *Builder, op: ram.Op, address: usize) !void {
        try s.relocations.append(s.a, s.pc());
        try s.put(op, address);
    }
    fn store(s: *Builder, value: u128) !usize {
        if (value > mask(s.b.bits)) return error.WordTooSmall;
        const i = s.data.items.len;
        if (i == s.b.data) return error.DataLimit;
        try s.data.append(s.a, value);
        return i;
    }
    fn constant(s: *Builder, value: u128) !usize {
        const v = try s.constants.getOrPut(s.a, value);
        if (!v.found_existing) v.value_ptr.* = try s.store(value);
        return v.value_ptr.*;
    }

    fn child(s: *Builder, i: usize, bit: u1) !usize {
        if (i >= s.d.vertices.len) return error.MissingRecipe;
        const node = s.d.vertices[i];
        if (node.answer != null) return error.InvalidDictionary;
        const v = node.next[bit] orelse return error.MissingRecipe;
        if (v <= i or v >= s.d.vertices.len) return error.InvalidDictionary;
        return v;
    }
    /// At every internal node both children are required, including
    /// combinations that no valid external assignment will reach.
    fn visit(s: *Builder, i: usize, remaining: usize) !void {
        if (remaining != 0) {
            try s.visit(try s.child(i, 0), remaining - 1);
            try s.visit(try s.child(i, 1), remaining - 1);
            return;
        }
        if (i >= s.d.vertices.len) return error.MissingRecipe;
        const node = s.d.vertices[i];
        if (node.next[0] != null or node.next[1] != null) return error.InvalidDictionary;
        const sign = node.answer orelse return error.MissingRecipe;
        const digit: u128 = switch (sign) {
            -1 => 1,
            1 => 2,
            0 => 0,
            else => return error.InvalidDigit,
        };
        _ = try s.store(digit);
    }
    fn project(s: *Builder, p: tree.Prepared) !Table {
        try s.u.charge(s.b, p.header.len);
        var root: usize = 0;
        for (p.header) |bit| root = try s.child(root, bit);
        const v = try s.tables.getOrPut(s.a, root);
        if (v.found_existing) {
            if (v.value_ptr.inputs != p.inputs) return error.InvalidDictionary;
            return v.value_ptr.*;
        }
        if (p.inputs >= @bitSizeOf(usize)) return error.TableLimit;
        if (p.inputs >= s.b.bits) return error.WordTooSmall;
        const rows = @as(usize, 1) << @intCast(p.inputs);
        if (rows > s.b.table_words - s.u.table_words) return error.TableLimit;
        if (rows > s.b.data - s.data.items.len) return error.DataLimit;
        try s.u.charge(s.b, 2 * @as(u128, rows) - 1);
        s.u.tables += 1;
        s.u.table_words += rows;
        v.value_ptr.* = .{ .base = s.data.items.len, .inputs = p.inputs };
        try s.visit(root, p.inputs);
        return v.value_ptr.*;
    }

    /// Assemble the low bits of the lookup address in the accumulator.
    /// The table offset and fixed setting bits are added only once.
    fn query(s: *Builder, o: Origin, t: Table, locations: []const tasks.Address) !void {
        const bits = s.b.bits;
        var offset = t.base;
        var partial = false;
        var i: usize = 0;
        while (i < locations.len) {
            const x = o.resolve(locations[i]);
            if (x == .fixed) {
                offset += @as(usize, x.fixed) << @intCast(locations.len - 1 - i);
                i += 1;
                continue;
            }
            const word = x.index() / bits;
            const first = x.index() % bits;
            var size: usize = 1;
            while (size < bits - first and i + size < locations.len and
                x.next(o.resolve(locations[i + size]), size)) size += 1;
            s.u.spans += 1;
            if (partial) try s.local(.store, o.workspace);
            if (x == .external) {
                try s.put(.load, word);
            } else {
                try s.local(.load, o.workspace + 1 + word);
            }
            const right = bits - first - size;
            if (right != 0) try s.put(.shr, right);
            if (first != 0) try s.put(.@"and", try s.constant(mask(size)));
            i += size;
            if (i < locations.len) try s.put(.shl, locations.len - i);
            if (partial) try s.local(.@"or", o.workspace);
            partial = true;
        }
        if (!partial) {
            try s.put(.constant, offset);
        } else if (offset != 0) {
            try s.put(.add, try s.constant(offset));
        }
        try s.local(.store, o.workspace);
        try s.local(.load, o.workspace);
        s.code.items[s.pc() - 1].indirect = true;
        try s.traps.append(s.a, s.pc());
        try s.put(.branch_zero, 0);
        try s.put(.sign, 0);
    }

    /// All alternatives jump over one another. On successful runs every
    /// conditional in the branch either verifies zero padding or falls
    /// through a nonzero query. This fixes the time of each guess.
    fn branch(s: *Builder, t: plan.Setting, base: usize, prefix: usize, last: bool) !Branch {
        try t.check(s.a, s.b, &s.u);
        const bits = s.b.bits;
        const p = t.plan;
        const map = try t.inverse(s.a);
        defer s.a.free(map);
        const o = Origin{ .pins = map, .base = base, .workspace = 0 };
        const n = words(p.report.traffic, bits);
        s.u.message_words = try math.add(usize, s.u.message_words, n);
        const guesses = try s.mem.alloc(usize, n);
        const invalid = try s.mem.alloc(u128, n);
        @memset(invalid, mask(bits));
        for (p.active) |i| invalid[i / bits] ^= @as(u128, 1) << @intCast(bits - 1 - i % bits);
        const entry = s.pc();
        var skipped: usize = 0;
        for (guesses, invalid, 0..) |*at, bad, i| {
            at.* = prefix + (s.pc() - entry) - skipped;
            try s.put(.guess, 0);
            try s.local(.store, o.workspace + 1 + i);
            if (bad != 0) {
                try s.put(.@"and", try s.constant(bad));
                try s.put(.branch_zero, s.pc() + 2);
                try s.put(.reject, 0);
                skipped += 1;
            }
        }
        for (p.queries) |q| {
            const table = try s.project(p.recipes[q.recipe]);
            try s.query(o, table, q.locations);
        }
        if (!last) {
            try s.put(.constant, 0);
            try s.put(.branch_zero, 0);
        }
        return .{ .start = entry, .steps = prefix + (s.pc() - entry) - skipped, .traffic = p.report.traffic, .guesses = guesses, .invalid = invalid, .active = try s.mem.dupe(usize, p.active) };
    }

    fn menu(s: *Builder, x: plan.Block, base: usize) !Menu {
        const n = x.settings.len;
        const branches = try s.mem.alloc(Branch, n);
        const entry = s.pc();
        if (n == 0) try s.put(.reject, 0);
        if (n > 1) {
            // Dispatch by a decrementing counter. No out-of-range
            // integer reaches a branch, even at the word boundary.
            if (n - 1 > mask(s.b.bits)) return error.WordTooSmall;
            const one = try s.constant(1);
            try s.put(.guess, 0);
            for (0..n) |i| {
                if (i != 0) try s.put(.sub, one);
                try s.put(.branch_zero, 0);
            }
            try s.put(.reject, 0);
        }
        // All active messages are stored before their first read. Each
        // partial address goes through a store before its OR or indirect
        // load. Later blocks can therefore reuse the exact same scratch.
        var work: usize = 0;
        var peak: usize = if (n == 0) 1 else 0;
        for (branches, x.settings, 0..) |*out, t, i| {
            if (n > 1) s.code.items[entry + 1 + 2 * i].arg = s.pc();
            const prefix = if (n == 1) 0 else 2 + 2 * i;
            out.* = try s.branch(t, base, prefix, i + 1 == n);
            peak = @max(peak, out.steps);
            work = @max(work, 1 + out.guesses.len);
        }
        // The final instruction of every non-final branch is its jump.
        if (n > 1) for (branches[1..]) |next| {
            s.code.items[next.start - 1].arg = s.pc();
        };
        if (work > s.b.capacity) return error.CapacityLimit;
        s.workspace = @max(s.workspace, work);
        return .{ .width = try x.width(), .alternatives = branches, .peak = peak, .offset = 0, .workspace = work };
    }
};
