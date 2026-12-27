//! Uniform finite signed RAM for a sequence of graph blocks.
//! The image and choice schedule are fixed before assigning any pins.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const tasks = @import("tasks.zig");
const ram = @import("ram.zig");
const cpu = @import("tag_cpu.zig");
const rtl = @import("routing.zig");
const net = @import("tag_net.zig");
const code = @import("island_ram_code.zig");
const plan = @import("island_ram_plan.zig");
const Choice = plan.Choice;

pub const Layout = struct {
    shape: cpu.Shape,
    pins: usize,

    /// The exposed pin range starts immediately after the code and
    /// precedes the unused low bits of the last external word.
    pub fn start(x: Layout) !usize {
        return math.mul(usize, x.shape.code, 2 * @as(usize, x.shape.bits));
    }
    pub fn inputs(x: Layout) !usize {
        const data = try math.mul(usize, x.shape.data, x.shape.bits);
        return math.add(usize, try x.start(), data);
    }
    pub fn settings(x: Layout) !usize {
        try x.validate();
        return (try x.inputs()) - x.pins;
    }
    pub fn validate(x: Layout) !void {
        const s = x.shape;
        if (s.bits < 5 or s.bits > 128 or s.code == 0 or s.steps == 0 or s.capacity == 0 or
            s.data > s.capacity or code.words(x.pins, s.bits) > s.data)
            return error.InvalidShape;
        const init = 2 * @as(u128, s.code);
        const mem = init + s.capacity;
        if (mem > math.maxInt(usize)) return error.Overflow;
        const top = code.mask(s.bits);
        if (mem - 1 > top or @as(u128, s.steps) * 4 - 1 > top) return error.WordTooSmall;
        _ = try x.inputs();
    }
    pub fn accepts(x: Layout, p: Program) !void {
        try x.validate();
        const s = p.layout();
        const t = s.shape;
        const h = x.shape;
        if (s.pins != x.pins or t.bits != h.bits) return error.IncompatibleProgram;
        if (t.code > h.code or t.data > h.data or t.steps > h.steps or t.capacity > h.capacity)
            return error.ProgramTooLarge;
    }
    pub fn include(x: *Layout, p: Program) !void {
        const y = p.layout();
        if (x.shape.bits != y.shape.bits or x.pins != y.pins) return error.IncompatibleProgram;
        const u = x.shape;
        const v = y.shape;
        const big = Layout{ .pins = x.pins, .shape = .{ .bits = u.bits, .code = @max(u.code, v.code), .data = @max(u.data, v.data), .steps = @max(u.steps, v.steps), .capacity = @max(u.capacity, v.capacity) } };
        try big.validate();
        x.* = big;
    }
    pub fn common(programs: []const Program) !Layout {
        if (programs.len == 0) return error.InvalidShape;
        var x = programs[0].layout();
        for (programs[1..]) |p| try x.include(p);
        try x.validate();
        return x;
    }
    pub fn hardware(x: Layout, a: A, tag: rtl.Tag, cap: net.Budget) !@import("island_ram_hardware.zig").Hardware {
        return @import("island_ram_hardware.zig").Hardware.init(a, x, tag, cap);
    }
};

/// Owns both slices of the padded machine. Data addresses stay relative
/// to the end of the code, so code padding leaves all operands unchanged.
pub const Loaded = struct {
    allocator: A,
    machine: ram.Machine,

    pub fn deinit(v: *Loaded) void {
        v.allocator.free(v.machine.input);
        v.allocator.free(v.machine.code);
        v.* = undefined;
    }
    pub fn same(x: Loaded, y: Loaded) bool {
        const p = x.machine;
        const q = y.machine;
        if (!std.meta.eql(cpu.Shape.of(p), cpu.Shape.of(q)) or !std.mem.eql(u128, p.input, q.input)) return false;
        for (p.code, q.code) |i, j| if (!std.meta.eql(i, j)) return false;
        return true;
    }
};

pub const Selection = struct {
    arena: std.heap.ArenaAllocator,
    choices: []Choice,
    pub fn deinit(x: *Selection) void {
        x.arena.deinit();
        x.* = undefined;
    }
};

pub const Path = struct {
    loaded: Loaded,
    guesses: []u128,
    trace: ?ram.Trace,

    pub fn sign(v: Path) i8 {
        return if (v.trace) |t| t.sign else 0;
    }
    pub fn deinit(v: *Path) void {
        if (v.trace) |*t| t.deinit();
        v.loaded.allocator.free(v.guesses);
        v.loaded.deinit();
        v.* = undefined;
    }
    pub fn verify(v: Path, a: A, p: Program, x: Layout, open: []const u1, choices: []const Choice) !void {
        var loaded = try p.load(a, x, open);
        defer loaded.deinit();
        if (!v.loaded.same(loaded)) return error.InvalidProgram;
        const g = try p.guesses(a, x, choices);
        defer a.free(g);
        if (!std.mem.eql(u128, g, v.guesses)) return error.InvalidGuesses;
        const m = loaded.machine;
        if (v.trace) |t| {
            if (!try m.verify(a, g, t)) return error.InvalidTrace;
            var w = try p.decode(a, x, g);
            defer w.deinit();
            for (w.choices, choices) |r, s| if (r.setting != s.setting or !std.mem.eql(u1, r.shared, s.shared))
                return error.InvalidGuesses;
        } else if (try m.execute(a, g)) |t| {
            var actual = t;
            actual.deinit();
            return error.UnexpectedAcceptance;
        }
    }
};

pub const Program = struct {
    arena: std.heap.ArenaAllocator,
    image: code.Image,

    pub fn deinit(p: *Program) void {
        p.arena.deinit();
        p.* = undefined;
    }
    pub fn compile(a: A, blocks: []const plan.Block, d: tasks.tree.Dictionary, b: plan.Limits) !Program {
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        const image = try code.Image.assemble(arena.allocator(), a, blocks, d, b);
        const p = Program{ .arena = arena, .image = image };
        try p.layout().validate();
        return p;
    }
    pub fn verify(p: Program, a: A, blocks: []const plan.Block, d: tasks.tree.Dictionary, b: plan.Limits) !void {
        var expected = try compile(a, blocks, d, b);
        defer expected.deinit();
        if (!p.image.same(expected.image)) return error.InvalidProgram;
    }
    pub fn layout(p: Program) Layout {
        const i = p.image;
        return .{ .pins = i.stats.pins, .shape = .{ .code = i.code.len, .data = i.data.len, .steps = i.steps, .bits = i.bits, .capacity = i.capacity } };
    }

    /// Slots intervening between the actual program and the common cap
    /// are canonical zero words. Only the initial pin words vary.
    pub fn load(p: Program, a: A, x: Layout, open: []const u1) !Loaded {
        try x.accepts(p);
        if (open.len != x.pins) return error.InvalidPinCount;
        const instructions = try a.alloc(ram.Instruction, x.shape.code);
        errdefer a.free(instructions);
        @memcpy(instructions[0..p.image.code.len], p.image.code);
        @memset(instructions[p.image.code.len..], .{ .op = .reject });
        const input = try a.alloc(u128, x.shape.data);
        errdefer a.free(input);
        @memcpy(input[0..p.image.data.len], p.image.data);
        @memset(input[p.image.data.len..], 0);
        try code.pack(input[0..code.words(open.len, x.shape.bits)], open, x.shape.bits);
        return .{ .allocator = a, .machine = .{ .bits = x.shape.bits, .capacity = x.shape.capacity, .input = input, .code = instructions, .steps = x.shape.steps } };
    }

    fn assign(p: Program, out: []u128, choices: []const Choice) !void {
        if (choices.len != p.image.menus.len or out.len < p.image.steps) return error.InvalidChoice;
        @memset(out, 0);
        const bits = p.image.bits;
        var first: usize = 0;
        for (p.image.menus, choices) |m, t| {
            if (t.setting >= m.alternatives.len) return error.InvalidChoice;
            const r = m.alternatives[t.setting];
            if (r.steps >= out.len - first or t.shared.len != r.traffic or r.guesses.len != code.words(r.traffic, bits)) return error.InvalidChoice;
            if (m.alternatives.len > 1) out[first] = t.setting;
            for (r.guesses, 0..) |position, i| {
                if (position >= r.steps) return error.InvalidProgram;
                const left = i * bits;
                const field = t.shared[left..][0..@min(bits, t.shared.len - left)];
                try code.pack(out[first + position ..][0..1], field, bits);
            }
            first += r.steps;
        }
    }

    /// A nonzero pad is representable for negative tests. The compiled
    /// RAM rejects it, and decode also rejects it.
    pub fn guesses(p: Program, a: A, x: Layout, choices: []const Choice) ![]u128 {
        try x.accepts(p);
        const g = try a.alloc(u128, x.shape.steps);
        errdefer a.free(g);
        try p.assign(g, choices);
        return g;
    }

    /// Inverse of the canonical encoding. No sign or memory values are
    /// used here. A syntactically valid choice may still hit a zero table.
    pub fn decode(p: Program, a: A, x: Layout, g: []const u128) !Selection {
        try x.accepts(p);
        if (g.len != x.shape.steps) return error.InvalidGuesses;
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        const mem = arena.allocator();
        const choices = try mem.alloc(Choice, p.image.menus.len);
        var first: usize = 0;
        const bits = p.image.bits;
        for (p.image.menus, choices) |m, *t| {
            const k = if (m.alternatives.len == 1) 0 else g[first];
            if (k >= m.alternatives.len) return error.InvalidChoice;
            const r = m.alternatives[@intCast(k)];
            if (r.steps >= g.len - first or r.guesses.len != r.invalid.len or r.guesses.len != code.words(r.traffic, bits))
                return error.InvalidProgram;
            for (r.guesses, r.invalid) |i, bad| {
                if (i >= r.steps) return error.InvalidProgram;
                if (g[first + i] & bad != 0) return error.InvalidPadding;
            }
            const msg = try mem.alloc(u1, r.traffic);
            for (msg, 0..) |*v, j| v.* = @truncate(g[first + r.guesses[j / bits]] >> @intCast(bits - 1 - j % bits));
            t.* = .{ .setting = @intCast(k), .shared = msg };
            first += r.steps;
        }
        const expected = try p.guesses(a, x, choices);
        defer a.free(expected);
        if (!std.mem.eql(u128, g, expected)) return error.InvalidGuesses;
        return .{ .arena = arena, .choices = choices };
    }

    pub fn runIn(p: Program, a: A, x: Layout, open: []const u1, choices: []const Choice) !Path {
        var loaded = try p.load(a, x, open);
        errdefer loaded.deinit();
        const g = try p.guesses(a, x, choices);
        errdefer a.free(g);
        return .{ .loaded = loaded, .guesses = g, .trace = try loaded.machine.execute(a, g) };
    }

    pub fn run(p: Program, a: A, open: []const u1, choices: []const Choice) !Path {
        return p.runIn(a, p.layout(), open, choices);
    }

    /// Enumerate the product of local sums on one fixed external input.
    /// Padding is fixed before enumeration. External bits need no integer
    /// rank, regardless of the number of pins.
    pub fn contract(p: Program, a: A, open: []const u1, max_steps: u128) !tasks.Result {
        var input = try p.load(a, p.layout(), open);
        defer input.deinit();
        const m = input.machine;
        var e = try Counter.init(a, p.image.menus, max_steps / m.steps);
        defer e.deinit();
        const g = try a.alloc(u128, m.steps);
        defer a.free(g);
        var out = tasks.Result{ .assignments = e.count, .work = e.count * m.steps };
        var n: u128 = 0;
        while (n < e.count) : (n += 1) {
            try p.assign(g, try e.at(p.image.menus, n));
            if (try m.execute(a, g)) |r| {
                var trace = r;
                defer trace.deinit();
                out.value = try math.add(i128, out.value, trace.sign);
                out.surviving += 1;
            }
        }
        return out;
    }
};

/// Mixed-radix enumeration over independent local choices. The shared
/// backing buffers are valid until the next at() or deinit().
pub const Counter = struct {
    arena: std.heap.ArenaAllocator,
    totals: []u128,
    count: u128,
    choices: []Choice,
    buffers: [][]u1,

    pub fn deinit(c: *Counter) void {
        c.arena.deinit();
        c.* = undefined;
    }

    // The same radix calculation drives the planner and the executor.
    fn radix(m: code.Menu, cap: u128) !u128 {
        var total: u128 = 0;
        for (m.alternatives) |branch| {
            if (branch.active.len >= 128) return error.OperationBudgetExceeded;
            const paths = @as(u128, 1) << @intCast(branch.active.len);
            if (paths > cap - total) return error.OperationBudgetExceeded;
            total += paths;
        }
        return total;
    }

    pub fn assignments(menus: []const code.Menu, limit: u128) !u128 {
        for (menus) |m| if (m.alternatives.len == 0) return 0;
        if (limit == 0) return error.OperationBudgetExceeded;
        var count: u128 = 1;
        for (menus) |m| count *= try radix(m, limit / count);
        return count;
    }

    pub fn init(a: A, menus: []const code.Menu, limit: u128) !Counter {
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        const mem = arena.allocator();
        const totals = try mem.alloc(u128, menus.len);
        const choices = try mem.alloc(Choice, menus.len);
        const buffers = try mem.alloc([]u1, menus.len);
        for (menus) |m| if (m.alternatives.len == 0)
            return .{ .arena = arena, .totals = totals, .count = 0, .choices = choices, .buffers = buffers };
        var count: u128 = 1;
        if (limit == 0) return error.OperationBudgetExceeded;
        for (menus, totals, buffers) |m, *v, *scratch| {
            const total = try radix(m, limit / count);
            var length: usize = 0;
            for (m.alternatives) |branch| length = @max(length, branch.traffic);
            v.* = total;
            scratch.* = try mem.alloc(u1, length);
            count *= total;
        }
        return .{ .arena = arena, .totals = totals, .count = count, .choices = choices, .buffers = buffers };
    }

    pub fn at(c: *Counter, menus: []const code.Menu, index: u128) ![]const Choice {
        if (index >= c.count or menus.len != c.choices.len) return error.InvalidChoice;
        var rank = index;
        for (menus, c.totals, c.choices, c.buffers) |m, n, *out, scratch| {
            var k = rank % n;
            rank /= n;
            for (m.alternatives, 0..) |z, i| {
                if (z.active.len >= 128) return error.InvalidChoice;
                const step = @as(u128, 1) << @intCast(z.active.len);
                if (k >= step) {
                    k -= step;
                    continue;
                }
                if (z.traffic > scratch.len) return error.InvalidChoice;
                const msg = scratch[0..z.traffic];
                @memset(msg, 0);
                for (z.active, 0..) |j, l| {
                    if (j >= msg.len) return error.InvalidChoice;
                    msg[j] = @truncate(k >> @intCast(l));
                }
                out.* = .{ .setting = i, .shared = msg };
                break;
            } else return error.InvalidChoice;
        }
        return c.choices;
    }
};
