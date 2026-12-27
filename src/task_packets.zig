//! Two-packet dictionary queries and tiled memory verification, §11.
//! Little-endian record offsets in a stream of u64 words. A query
//! starts with a length marker, one read per key bit, and its answer.
const std = @import("std");
const math = std.math;
const t = std.testing;
const A = std.mem.Allocator;
const tasks = @import("tasks.zig");
const rounds = @import("rounds.zig");
const tiles = @import("feedback_tiles.zig");

fn add(x: usize, y: usize) !usize {
    return math.add(usize, x, y);
}
fn mul(x: usize, y: usize) !usize {
    return math.mul(usize, x, y);
}

pub const Budget = struct {
    log_h: u6,
    /// Total padded rows across all tasks.
    padded: usize,
    /// Total records that cross a packet boundary in the sort.
    exchanged: usize,
    /// Packet visits in the large-word model, separate from host work.
    visits: u128,
};

pub const Size = struct {
    rows: usize,
    addresses: usize,
    field: u6,
    bits: u7,
    packet: usize,
    grid: tiles.Grid,
    words: usize,
    table_key: usize,
    visits: u128,

    pub fn init(log_h: u6, rows: usize, addresses: usize, longest: usize) !Size {
        if (rows == 0 or addresses > rows or longest > rows) return error.InvalidShape;
        const r: usize = math.log2_int(usize, rows) + 1;
        if (r > 29) return error.RecordTooLarge;
        const bits = 2 * r + 5;
        const h: u64 = @as(u64, 1) << log_h;
        const count = h / (100 * bits);
        if (count == 0) return error.PacketTooSmall;
        const packet = math.cast(usize, math.floorPowerOfTwo(u64, count)) orelse return error.Overflow;
        if (longest != 0 and longest + 2 > packet) return error.QueryTooLong;
        if (!rounds.Exponent.dictionary.fits(log_h, longest, 1)) return error.KeyTooLong;
        const n = try math.ceilPowerOfTwo(usize, @max(packet, rows));
        const grid = try tiles.Grid.init(n, packet);
        const height: usize = math.log2_int(usize, n);
        const control: usize = 64 + 4 * height + 4 * @as(usize, log_h);
        // Two neighboring trace packets and the corresponding
        // instruction and initialization packets.
        const key = try add(try mul(4 * bits, packet), control);
        if (key >= h / 4 or @as(u128, key) + log_h > h / 2) return error.TableTooLarge;
        const total = try mul(n, bits);
        return .{ .rows = rows, .addresses = addresses, .field = @intCast(r), .bits = @intCast(bits), .packet = packet, .grid = grid, .words = try math.divCeil(usize, total, 64), .table_key = key, .visits = @as(u128, grid.tiles) * (6 + 2 * grid.layers) };
    }
};

const Opcode = enum(u3) { pad, initialize, begin, read, answer, halt };
const Event = struct {
    op: Opcode,
    index: usize = 0,
    value: u2 = 0,
    fn encode(e: Event, size: Size, i: usize) u64 {
        if (e.op == .pad) return 0;
        const pos = @as(u64, i) << size.field;
        return ((pos | @as(u64, e.index)) << 5) | (@as(u64, e.value) << 3) | @intFromEnum(e.op);
    }
};

/// Each record has at most 63 bits and touches at most two words.
/// Bits beyond the last padded row must be zero.
pub const Packed = struct {
    size: Size,
    data: []u64,
    fn init(a: A, size: Size) !Packed {
        const data = try a.alloc(u64, size.words);
        @memset(data, 0);
        return .{ .size = size, .data = data };
    }
    fn store(p: Packed, i: usize, event: Event) void {
        const v = event.encode(p.size, i);
        const start = i * p.size.bits;
        const at = start / 64;
        const k: u6 = @truncate(start);
        p.data[at] |= v << k;
        if (@as(usize, k) + p.size.bits > 64) p.data[at + 1] |= v >> (0 -% k);
    }
    fn read(p: Packed, i: usize) u64 {
        const start = i * p.size.bits;
        const at = start / 64;
        const k: u6 = @truncate(start);
        var x = p.data[at] >> k;
        if (@as(usize, k) + p.size.bits > 64) x |= p.data[at + 1] << (0 -% k);
        return x & ((@as(u64, 1) << @as(u6, @intCast(p.size.bits))) - 1);
    }
    fn check(p: Packed, i: usize, event: Event) !void {
        if (p.read(i) != event.encode(p.size, i)) return error.InvalidEvent;
    }
    fn finish(p: Packed) !void {
        for (p.size.rows..p.size.grid.rows) |i| if (p.read(i) != 0) return error.NonzeroPadding;
        const r: u6 = @truncate(p.size.grid.rows * p.size.bits);
        if (r != 0 and (p.data[p.data.len - 1] >> r) != 0) return error.NonzeroPadding;
    }
};

pub const Local = struct {
    sign: i8 = 1,
    queries: usize = 0,
    crosses: usize = 0,
};

/// Evaluate every marker in the first packet. The caller supplies
/// precisely two neighboring packets, with a zero successor at the end.
/// Address consistency and timestamps are checked by the schedule.
pub fn local(a: A, d: tasks.tree.Dictionary, field: u6, left: []const u64, right: []const u64) !Local {
    if (left.len == 0 or left.len != right.len or field == 0 or field > 29) return error.InvalidShape;
    var out = Local{};
    const mask = (@as(u64, 1) << field) - 1;
    for (left, 0..) |v, i| {
        if (v & 7 != @intFromEnum(Opcode.begin)) continue;
        const n: usize = @intCast((v >> 5) & mask);
        if (n + 2 > left.len) return error.QueryTooLong;
        const key = try a.alloc(u1, n);
        defer a.free(key);
        for (key, i + 1..) |*bit, j| {
            const x = if (j < left.len) left[j] else right[j - left.len];
            if (x & 7 != @intFromEnum(Opcode.read) or (x & 16) != 0) return error.InvalidEvent;
            bit.* = @truncate(x >> 3);
        }
        const j = i + 1 + n;
        const ans = if (j < left.len) left[j] else right[j - left.len];
        const y = try d.require(key);
        if ((ans & 31) != (@as(u64, try reply(y)) << 3) | @as(u64, @intFromEnum(Opcode.answer))) return error.InvalidAnswer;
        out.sign *= y;
        out.queries += 1;
        if (j >= left.len) out.crosses += 1;
    }
    return out;
}

fn neighboring(a: A, d: tasks.tree.Dictionary, p: Packed) !Local {
    const width = p.size.packet;
    const window = try a.alloc(u64, try mul(2, width));
    defer a.free(window);
    const left = window[0..width];
    const right = window[width..];
    for (right, 0..) |*r, i| r.* = p.read(i);
    var out = Local{};
    for (0..p.size.grid.tiles) |j| {
        @memcpy(left, right);
        if (j + 1 == p.size.grid.tiles) @memset(right, 0) else {
            for (right, 0..) |*r, i| r.* = p.read((j + 1) * width + i);
        }
        const z = try local(a, d, p.size.field, left, right);
        out.sign *= z.sign;
        out.queries += z.queries;
        out.crosses += z.crosses;
    }
    return out;
}

const Input = union(enum) { header: u1, entry: tasks.Address };
const Query = struct {
    position: usize,
    recipe: usize,
    locals: []const usize,
};
const Worker = struct {
    init: []Input,
    queries: []Query,
    cap: tasks.Cost,
    size: Size,
};
pub const Report = struct {
    workers: usize = 0,
    rows: usize = 0,
    padded: usize = 0,
    packets: usize = 0,
    exchanged: usize = 0,
    visits: u128 = 0,
    table_key: usize = 0,
    longest: usize = 0,

    fn charge(r: *Report, s: Size, longest: usize, b: Budget) !void {
        r.workers += 1;
        r.rows = try add(r.rows, s.rows);
        r.padded = try add(r.padded, s.grid.rows);
        r.packets = try add(r.packets, s.grid.tiles);
        r.exchanged = try add(r.exchanged, s.grid.traffic);
        r.visits = try math.add(u128, r.visits, s.visits);
        r.table_key = @max(r.table_key, s.table_key);
        r.longest = @max(r.longest, longest);
        if (r.padded > b.padded) return error.RowLimit;
        if (r.exchanged > b.exchanged) return error.TrafficLimit;
        if (r.visits > b.visits) return error.VisitLimit;
    }
};

pub const Program = struct {
    arena: std.heap.ArenaAllocator,
    plan: tasks.Plan,
    log_h: u6,
    workers: []Worker,
    report: Report,

    pub fn deinit(p: *Program) void {
        p.arena.deinit();
        p.* = undefined;
    }

    /// Borrow an issued plan. No external or shared values are needed.
    pub fn compile(a: A, p: tasks.Plan, b: Budget) !Program {
        if (p.tasks.len > b.padded) return error.RowLimit;
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        const mem = arena.allocator();
        const workers = try mem.alloc(Worker, p.tasks.len);
        const Cursor = struct { header: usize = 0, query: usize = 0, longest: usize = 0 };
        const slots = try mem.alloc(Cursor, p.tasks.len);
        @memset(slots, .{});
        for (p.queries) |q| {
            const r = p.recipes[q.recipe];
            const c = &slots[q.task];
            c.header = try add(c.header, r.header.len);
            c.longest = @max(c.longest, r.keyBits());
        }
        var report = Report{};
        for (workers, p.tasks, slots) |*worker, cap, *cursor| {
            const n = try add(cap.reads, cursor.header);
            const count = try add(try add(n, cap.keys), try add(1, try mul(2, cap.positions)));
            if (count > 2 * @as(u128, cap.work)) return error.InconsistentPlan;
            const size = try Size.init(b.log_h, count, n, cursor.longest);
            try report.charge(size, cursor.longest, b);
            worker.* = .{ .init = try mem.alloc(Input, n), .queries = try mem.alloc(Query, cap.positions), .cap = cap, .size = size };
            cursor.header = cap.reads;
        }
        for (p.deliveries) |delivery| {
            const loc = delivery.source;
            workers[delivery.task].init[loc.local] = .{ .entry = loc };
        }
        for (p.queries, 0..) |q, pos| {
            const c = &slots[q.task];
            const w = &workers[q.task];
            const r = p.recipes[q.recipe];
            const locals = try mem.alloc(usize, r.keyBits());
            for (r.header, 0..) |bit, i| {
                locals[i] = c.header;
                w.init[c.header] = .{ .header = bit };
                c.header += 1;
            }
            for (q.locations, locals[r.header.len..]) |addr, *id| {
                if (addr.local >= w.cap.reads) return error.InconsistentPlan;
                id.* = addr.local;
            }
            w.queries[c.query] = .{ .position = pos, .recipe = q.recipe, .locals = locals };
            c.query += 1;
        }
        for (workers, slots) |w, c| if (c.header != w.init.len or c.query != w.queries.len) return error.InconsistentPlan;
        return .{ .arena = arena, .plan = p, .log_h = b.log_h, .workers = workers, .report = report };
    }
};

const Path = struct {
    open: []const u1,
    shared: []const u1,
    dictionary: tasks.tree.Dictionary,

    fn start(x: Path, p: tasks.Plan) !i8 {
        if (x.open.len != p.report.open or x.shared.len != p.report.traffic) return error.InvalidShape;
        for (p.padding) |i| if (x.shared[i] != 0) return 0;
        return 1;
    }
    fn fetch(x: Path, s: Input) u1 {
        return switch (s) {
            .header => |b| b,
            .entry => |addr| if (addr.open) x.open[addr.index] else x.shared[addr.index],
        };
    }
};

const Log = struct {
    records: Packed,
    memory: tiles.Tape,
    fn deinit(l: *Log, a: A) void {
        a.free(l.records.data);
        l.memory.deinit();
    }
};

fn reply(v: i8) !u2 {
    return switch (v) {
        0 => 0,
        1 => 1,
        -1 => 2,
        else => error.InvalidAnswer,
    };
}

const Mode = union(enum) { emit: []i8, verify: []const i8 };
const Counter = struct {
    sign: i8,
    crosses: usize = 0,

    fn event(_: *Counter, packet: Packed, i: usize, e: Event, mode: Mode) !void {
        switch (mode) {
            .emit => packet.store(i, e),
            .verify => try packet.check(i, e),
        }
    }

    fn worker(c: *Counter, a: A, w: Worker, x: Path, packed_rows: Packed, mode: Mode) ![]tiles.Row {
        const size = w.size;
        const s = packed_rows;
        if (!std.meta.eql(s.size, size) or s.data.len != size.words) return error.InvalidSize;
        const data = try a.alloc(tiles.Row, size.grid.rows);
        errdefer a.free(data);
        for (data, 0..) |*row, i| row.* = .{ .time = i, .address = 0, .before = 0, .after = 0, .write = false };
        for (w.init, 0..) |source, i| {
            const v = x.fetch(source);
            try c.event(s, i, .{ .op = .initialize, .index = i + 1, .value = v }, mode);
            data[i].address = i + 1;
            data[i].after = v;
            data[i].write = true;
        }
        var tick = w.init.len;
        for (w.queries) |q| {
            const first = tick / size.packet;
            try c.event(s, tick, .{ .op = .begin, .index = q.locals.len }, mode);
            tick += 1;
            const bits = try a.alloc(u1, q.locals.len);
            defer a.free(bits);
            for (q.locals, bits) |loc, *v| {
                v.* = switch (mode) {
                    .emit => x.fetch(w.init[loc]),
                    .verify => @truncate(s.read(tick) >> 3),
                };
                // Only the address is known to the processor. The
                // later sorted check must justify the returned bit.
                try c.event(s, tick, .{ .op = .read, .index = loc + 1, .value = v.* }, mode);
                data[tick].address = loc + 1;
                data[tick].before = v.*;
                data[tick].after = v.*;
                tick += 1;
            }
            if (tick / size.packet > first + 1) return error.QueryTooLong;
            if (mode == .emit and tick / size.packet != first) c.crosses += 1;
            const y = switch (mode) {
                .emit => try x.dictionary.require(bits),
                .verify => |answers| answers[q.position],
            };
            const encoded = try reply(y);
            switch (mode) {
                .emit => |answers| {
                    s.store(tick, .{ .op = .answer, .value = encoded });
                    answers[q.position] = y;
                    c.sign *= y;
                },
                .verify => if (s.read(tick) != (Event{ .op = .answer, .value = encoded }).encode(size, tick)) return error.InvalidAnswer,
            }
            tick += 1;
        }
        try c.event(s, tick, .{ .op = .halt }, mode);
        if (tick + 1 != size.rows) return error.InvalidSize;
        try s.finish();
        return data;
    }
};

pub const Proof = struct {
    allocator: A,
    logs: []Log,
    answers: []i8,
    sign: i8,
    crossing_queries: usize,

    pub fn deinit(v: *Proof) void {
        for (v.logs) |*l| l.deinit(v.allocator);
        v.allocator.free(v.logs);
        v.allocator.free(v.answers);
        v.* = undefined;
    }

    /// Verify every event including the chronological inputs, then
    /// replay each tile using its own rows and checked XOR exchanges.
    pub fn check(v: Proof, a: A, p: Program, d: tasks.tree.Dictionary, open: []const u1, shared: []const u1) !i8 {
        const x = Path{ .open = open, .shared = shared, .dictionary = d };
        if (p.workers.len != v.logs.len or p.plan.queries.len != v.answers.len) return error.InvalidShape;
        var state = Counter{ .sign = try x.start(p.plan) };
        for (p.workers, v.logs) |w, log| {
            const rows = try state.worker(a, w, x, log.records, .{ .verify = v.answers });
            defer a.free(rows);
            const grid = w.size.grid;
            const result = try neighboring(a, d, log.records);
            if (result.queries != w.queries.len) return error.InvalidReport;
            state.sign *= result.sign;
            state.crosses += result.crosses;
            for (0..grid.tiles) |j| {
                try log.memory.local(a, grid, w.size.addresses + 1, j, rows[j * grid.tile ..][0..grid.tile]);
            }
        }
        if (state.sign != v.sign or state.crosses != v.crossing_queries) return error.InvalidReport;
        return v.sign;
    }
};

pub fn issue(a: A, p: Program, d: tasks.tree.Dictionary, open: []const u1, shared: []const u1) !Proof {
    const x = Path{ .open = open, .shared = shared, .dictionary = d };
    var state = Counter{ .sign = try x.start(p.plan) };
    const answers = try a.alloc(i8, p.plan.queries.len);
    errdefer a.free(answers);
    const logs = try a.alloc(Log, p.workers.len);
    var ready: usize = 0;
    errdefer {
        for (logs[0..ready]) |*l| l.deinit(a);
        a.free(logs);
    }
    for (p.workers, logs) |w, *l| {
        const r = try Packed.init(a, w.size);
        errdefer a.free(r.data);
        const rows = try state.worker(a, w, x, r, .{ .emit = answers });
        defer a.free(rows);
        l.* = .{ .records = r, .memory = try tiles.Tape.issue(a, w.size.grid, w.size.addresses + 1, rows, w.size.grid.traffic) };
        ready += 1;
    }
    return .{ .allocator = a, .logs = logs, .answers = answers, .sign = state.sign, .crossing_queries = state.crosses };
}

const test_budget = Budget{ .log_h = 18, .padded = 65536, .exchanged = 1000000, .visits = 1000000 };
const test_task = tasks.replicas.Budget{
    .plan = .{ .records = 8192, .open_bits = 128, .message_bits = 1024, .task_ports = 32, .task_work = 10000, .block_work = 50000, .key_bits = 512 },
    .lookup = .{ .key_bits = 512, .scratch_bits = 32, .operations = 2048 },
    .advice = .{ .rows = 4096, .vertices = 40960, .operations = 2000000 },
};

test "two adjacent packets read one whole dictionary key across an XOR receive port" {
    const a = t.allocator;
    const g = @import("program.zig").Gate;
    const base = @import("program.zig").Program{ .bits = 2, .pins = &.{1}, .gates = &.{ g.equal(1, 0), g.sign(0) } };
    var replica = try tasks.replicas.compile(a, .{ .program = base, .copies = 8, .interval = 1, .shifts = &.{ 7, 0 } }, test_task);
    defer replica.deinit();
    const plan = replica.plan;
    var pr = try Program.compile(a, plan, test_budget);
    defer pr.deinit();
    const data = [_]u1{ 1, 0, 0, 1, 0, 1, 0, 0 };
    var q = try issue(a, pr, replica.dictionary, &data, &data);
    defer q.deinit();
    try t.expectEqual(-1, try q.check(a, pr, replica.dictionary, &data, &data));
    try t.expect(try plan.verify(a, replica.dictionary, &data, &data, q.answers, q.sign));
    try t.expect(q.crossing_queries > 0);
    try t.expect(pr.report.exchanged > 0);
    var changed = data;
    changed[0] ^= 1;
    try t.expectError(error.InvalidEvent, q.check(a, pr, replica.dictionary, &changed, &data));
    var zero = try issue(a, pr, replica.dictionary, &changed, &data);
    defer zero.deinit();
    try t.expectEqual(0, try zero.check(a, pr, replica.dictionary, &changed, &data));
    var b = test_budget;
    b.padded = pr.report.padded - 1;
    try t.expectError(error.RowLimit, Program.compile(a, plan, b));
    b = test_budget;
    b.visits = pr.report.visits - 1;
    try t.expectError(error.VisitLimit, Program.compile(a, plan, b));
    b = test_budget;
    b.exchanged = pr.report.exchanged - 1;
    try t.expectError(error.TrafficLimit, Program.compile(a, plan, b));
    q.logs[0].memory.records[0].time += 1;
    try t.expectError(error.InvalidExchange, q.check(a, pr, replica.dictionary, &data, &data));
    q.logs[0].memory.records[0].time -= 1;
    q.answers[0] = 0;
    try t.expectError(error.InvalidAnswer, q.check(a, pr, replica.dictionary, &data, &data));
    q.answers[0] = 1;
    q.sign = 1;
    try t.expectError(error.InvalidReport, q.check(a, pr, replica.dictionary, &data, &data));
}

fn one(a: A, corrupt: bool) !void {
    const tree = tasks.tree;
    const recipe = tree.Tree{ .nodes = &.{try tree.Tree.fromLeaf(.{ .legs = 1, .data = &.{ 1, 1 } })} };
    var leaf = try recipe.prepare(a, test_task.lookup);
    defer leaf.deinit();
    const rs = [_]tree.Prepared{leaf};
    var d = try tree.Dictionary.compile(a, &rs, test_task.advice);
    defer d.deinit();
    const g = tasks.Layout{ .tasks = 1, .q = 1, .bases = &.{.{ .legs = 1, .owners = &.{0} }}, .messages = &.{}, .positions = &.{.{ .task = 0, .recipe = 0, .fields = &.{.{ .port = .{ .open = .{ .base = 0, .leg = 0, .group = 0 } } }} }} };
    var plan = try tasks.Plan.issue(a, g, &rs, test_task.plan);
    defer plan.deinit();
    var big = test_budget;
    big.log_h = 20;
    var program = try Program.compile(a, plan, big);
    defer program.deinit();
    var q = try issue(a, program, d, &.{1}, &.{});
    defer q.deinit();
    try t.expectEqual(1, try q.check(a, program, d, &.{1}, &.{}));
    if (corrupt) {
        const r = q.logs[0].records;
        try t.expectEqual(1, r.size.grid.tiles);
        const pos = (r.size.rows - 3) * r.size.bits + 3;
        r.data[pos / 64] ^= @as(u64, 1) << @as(u6, @truncate(pos));
        try t.expectError(error.StaleRead, q.check(a, program, d, &.{1}, &.{}));
        r.data[pos / 64] ^= @as(u64, 1) << @as(u6, @truncate(pos));
        const padding = r.size.rows * r.size.bits;
        r.data[padding / 64] ^= @as(u64, 1) << @as(u6, @truncate(padding));
        try t.expectError(error.NonzeroPadding, q.check(a, program, d, &.{1}, &.{}));
    }
}
test "a stale input to a constant dictionary answer is detected through memory" {
    try one(t.allocator, true);
    try t.checkAllAllocationFailures(t.allocator, one, .{false});
}
