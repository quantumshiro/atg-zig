//! Equation (11.3). Count whole-word visits, including startup,
//! advice initialization, both message endpoints and alignment.
const std = @import("std");
const A = std.mem.Allocator;
const math = std.math;
const t = std.testing;
const packets = @import("task_packets.zig");
const tasks = @import("tasks.zig");
const pack = @import("island_pack.zig");
const rounds = @import("rounds.zig");

fn add(x: u128, y: u128) !u128 {
    return math.add(u128, x, y);
}
fn mul(x: u128, y: u128) !u128 {
    return math.mul(u128, x, y);
}

pub const Settings = struct {
    /// Additional words for the public procedure, including plan generation.
    procedure: u128,
    /// Maximum multiplier on uniform-table task work.
    multiple: u128,
    /// Record width and padded height are bounded by c log₂ h.
    c: u16,
};

pub const Report = struct {
    log_h: u6,
    uniform: bool,
    pins: usize,
    shared: usize,
    endpoints: usize,
    moves: usize,
    chunks: u128,
    workers: usize,
    work: usize,
    advice: u128,
    starts: u128,
    visits: u128,
    cap: u128,
    slack: u128,

    pub fn load(r: Report) !u128 {
        return add(try add(r.pins, r.shared), r.slack);
    }
    pub fn factor(r: Report, opt: Settings) !u128 {
        const n = @as(u128, opt.c) * r.log_h;
        return add(13, try mul(try add(1, try mul(800 * n, opt.multiple)), 6 + 2 * n * n));
    }
    pub fn check(r: Report, size: u128) !void {
        if (!r.uniform) return error.VaryingTable;
        if (!rounds.Exponent.uniform_work.saves(r.log_h, r.slack, size)) return error.StartupTooLarge;
    }

    /// Recompute the plan-dependent measurements, including the
    /// instruction and bit widths of every processor.
    pub fn verify(r: Report, a: A, p: packets.Program, d: tasks.tree.Dictionary, opt: Settings, size: u128) !void {
        if (!std.meta.eql(r, try measure(a, p, d, opt))) return error.InvalidReport;
        try r.check(size);
    }
};

pub fn measure(a: A, p: packets.Program, d: tasks.tree.Dictionary, opt: Settings) !Report {
    if (opt.multiple == 0 or opt.c == 0 or p.log_h == 0) return error.InvalidScale;
    const h = @as(u128, 1) << p.log_h;
    const bits = @as(usize, opt.c) * p.log_h;
    var map = try pack.Map.compile(a, p.plan);
    defer map.deinit();
    const report = p.plan.report;
    var chunks: u128 = 0;
    for (map.moves) |q| chunks += try math.divCeil(u128, q.count, h);
    const fw = try add(report.open, report.traffic);
    if (chunks > 2 * (fw / h) + 1 + map.moves.len) return error.PackingCost;
    var uniform = true;
    for (p.plan.recipes) |pr| for (pr.tree.nodes) |v| switch (v.body) {
        .join => {},
        .leaf => |leaf| if (!leaf.uniform) {
            uniform = false;
        },
    };
    var header_bits: u128 = 0;
    var visits: u128 = 0;
    if (p.workers.len != p.plan.tasks.len) return error.InvalidPlan;
    for (p.workers, p.plan.tasks) |q, task| {
        if (!std.meta.eql(task, q.cap) or q.init.len < task.reads or q.size.rows > 2 * @as(u128, task.work)) return error.InvalidPlan;
        header_bits += q.init.len - task.reads;
        if (q.size.bits > bits or math.log2_int(usize, q.size.grid.rows) > bits) return error.RecordLimit;
        visits = try add(visits, q.size.visits);
        if (@as(u128, q.size.packet) * 100 * q.size.bits > h or h >= @as(u128, q.size.packet) * 200 * q.size.bits) return error.InvalidPlan;
    }
    if (visits != p.report.visits) return error.InvalidReport;
    // Charge all allocated trie vertices and the public header bits.
    // The 2^k word processor table is evaluated on demand on the host.
    const vertex = @sizeOf(@TypeOf(d.vertices[0]));
    const trie = try mul(d.vertices.len, vertex * 8);
    const advice = try math.divCeil(u128, try add(trie, header_bits), h);
    const overhead = try add(try add(opt.procedure, advice), try mul(12, 1 + @as(u128, map.moves.len)));
    const cap = try add(try add(12 * (fw / h), overhead), visits);
    const need = try math.divCeil(u128, report.work, opt.multiple);
    const slack = @max(need -| fw, try mul(h, try add(overhead, p.workers.len)));
    const out = Report{ .log_h = p.log_h, .uniform = uniform, .pins = report.open, .shared = report.traffic, .endpoints = report.reads, .moves = map.moves.len, .chunks = chunks, .workers = p.workers.len, .work = report.work, .advice = advice, .starts = overhead, .visits = visits, .cap = cap, .slack = slack };
    if (@as(u256, h) * cap > @as(u256, try out.load()) * try out.factor(opt)) return error.WorkLimit;
    return out;
}

/// Verify that an endpoint image really is the input to the
/// workers before replaying each local log and tiled sort.
pub fn replay(a: A, p: packets.Program, d: tasks.tree.Dictionary, pins: []const u1, shared: []const u1, image: pack.Words, v: packets.Proof) !i8 {
    var m = try pack.Map.compile(a, p.plan);
    defer m.deinit();
    var x = try pack.Words.init(a, pins);
    defer x.deinit(a);
    var w = try pack.Words.init(a, shared);
    defer w.deinit(a);
    try m.verify(p.plan, x, w, image);
    return v.check(a, p, d, pins, shared);
}

const limits = tasks.replicas.Budget{
    .plan = .{ .records = 8192, .open_bits = 128, .message_bits = 1024, .task_ports = 32, .task_work = 10000, .block_work = 50000, .key_bits = 512 },
    .lookup = .{ .key_bits = 512, .scratch_bits = 32, .operations = 2048 },
    .advice = .{ .rows = 4096, .vertices = 40960, .operations = 2000000 },
};

test "load all message ends including reversed XOR delivery, check the common cap" {
    const a = t.allocator;
    const g = @import("program.zig").Gate;
    var dataset = try tasks.replicas.compile(a, .{ .program = .{ .bits = 2, .pins = &.{1}, .gates = &.{ g.equal(1, 0), g.sign(0) } }, .copies = 8, .interval = 1, .shifts = &.{ 7, 0 } }, limits);
    defer dataset.deinit();
    var p = try packets.Program.compile(a, dataset.plan, .{ .log_h = 18, .padded = 1024, .exchanged = 6144, .visits = 1536 });
    defer p.deinit();
    const opt = Settings{ .procedure = 3, .multiple = 1, .c = 2 };
    const data = [_]u1{ 1, 0, 0, 1, 0, 1, 0, 0 };
    const d = dataset.dictionary;
    var v = try packets.issue(a, p, d, &data, &data);
    defer v.deinit();
    var m = try pack.Map.compile(a, p.plan);
    defer m.deinit();
    var words = try pack.Words.init(a, &data);
    defer words.deinit(a);
    var target = try m.pack(a, words, words);
    defer target.deinit(a);
    try t.expectEqual(-1, try replay(a, p, d, &data, &data, target, v));
    target.data[0] ^= 1 << 9;
    try t.expectError(error.WrongDelivery, replay(a, p, d, &data, &data, target, v));
    const r = try measure(a, p, d, opt);
    try t.expectEqual(3, r.moves);
    try t.expectEqual(3, r.chunks);
    try t.expectEqual(24, r.endpoints);
    try t.expectEqual(1536, r.visits);
    try t.expectEqual(1, r.advice);
    try t.expectEqual(1588, r.cap);
    try r.verify(a, p, d, opt, 1 << 26);
    try t.expectError(error.StartupTooLarge, r.check(1000));
    var low = opt;
    low.c = 1;
    try t.expectError(error.RecordLimit, measure(a, p, d, low));
    var fake = r;
    fake.cap -= 1;
    try t.expectError(error.InvalidReport, fake.verify(a, p, d, opt, 1 << 26));
}
