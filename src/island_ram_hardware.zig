//! The CPU interprets one bounded program from its open image.
//! Reclassify precisely the code, fixed advice and padding as stage
//! settings. All genuine exterior bits remain tensor pins in order.
const std = @import("std");
const A = std.mem.Allocator;
const machine = @import("island_ram_machine.zig");
const Layout = machine.Layout;
const Program = machine.Program;
const Choice = @import("island_ram_plan.zig").Choice;
const stage = @import("stage.zig");
const cpu = @import("tag_cpu.zig");
const ram = @import("tag_ram.zig");
const net = @import("tag_net.zig");
const rtl = @import("routing.zig");

pub const Hardware = struct {
    allocator: A,
    layout: Layout,
    tag: rtl.Tag,
    cap: net.Budget,
    fixed: net.Net,
    block: stage.Block,

    pub fn deinit(h: *Hardware) void {
        h.allocator.free(h.block.settings);
        h.fixed.deinit();
        h.* = undefined;
    }

    /// No specific code, external input, advice or guesses are required.
    pub fn init(a: A, x: Layout, tag: rtl.Tag, cap: net.Budget) !Hardware {
        try x.validate();
        const first = try x.start();
        const n = try x.settings();
        var cpu_block = try x.shape.hardware(a, tag, cap);
        errdefer cpu_block.deinit();
        var block = cpu_block.block;
        const ids = block.hardware.pins;
        if (ids.len != n + x.pins) return error.InvalidShape;
        const settings_ids = try a.alloc(usize, n);
        errdefer a.free(settings_ids);
        @memcpy(settings_ids[0..first], ids[0..first]);
        @memcpy(settings_ids[first..], ids[first + x.pins ..]);
        block.hardware.pins = ids[first..][0..x.pins];
        block.settings = settings_ids;
        const h = Hardware{ .allocator = a, .layout = x, .tag = tag, .cap = cap, .fixed = cpu_block, .block = block };
        try h.validate(a);
        return h;
    }

    pub fn validate(h: Hardware, a: A) !void {
        const x = h.layout;
        try x.validate();
        try h.fixed.validate(a);
        const first = try x.start();
        const q = h.fixed.block;
        const r = h.block;
        const ids = q.hardware.pins;
        if (ids.len != try x.inputs() or r.settings.len != try x.settings() or
            !std.mem.eql(usize, r.hardware.pins, ids[first..][0..x.pins]) or
            !std.mem.eql(usize, r.settings[0..first], ids[0..first]) or
            !std.mem.eql(usize, r.settings[first..], ids[first + x.pins ..]) or
            r.hardware.bits != q.hardware.bits or r.hardware.gates.len != q.hardware.gates.len or
            r.hardware.gates.ptr != q.hardware.gates.ptr or r.calls.len != q.calls.len or r.calls.ptr != q.calls.ptr)
            return error.InvalidHardware;
        for (r.calls) |c| if (c.enable != null or !std.meta.eql(c.tag, h.tag)) return error.InvalidHardware;
    }

    /// Extract the constant image bits in block.settings order.
    pub fn settings(h: Hardware, a: A, p: Program) ![]u1 {
        const x = h.layout;
        const open = try a.alloc(u1, x.pins);
        defer a.free(open);
        @memset(open, 0);
        var loaded = try p.load(a, x, open);
        defer loaded.deinit();
        const image = try loaded.machine.image(a);
        defer a.free(image);
        const n = try x.settings();
        const out = try a.alloc(u1, n);
        errdefer a.free(out);
        const b = x.shape.bits;
        const start = try x.start();
        for (out, 0..) |*v, i| {
            const j = if (i < start) i else i + x.pins;
            v.* = @truncate(image[j / b] >> @intCast(b - 1 - j % b));
        }
        return out;
    }

    /// Score one complete assignment, enforcing the supplied descriptor
    /// settings and external values as fixed boundary conditions.
    pub fn scoreSettings(h: Hardware, a: A, config: []const u1, open: []const u1, path: []const u1) !i8 {
        try h.validate(a);
        if (config.len != h.block.settings.len or open.len != h.layout.pins or path.len != h.fixed.path.len)
            return error.InvalidShape;
        for (config, h.block.settings) |b, id| if (path[id] != b) return 0;
        for (open, h.block.hardware.pins) |b, id| if (path[id] != b) return 0;
        return h.fixed.weight(a, path);
    }

    pub fn score(h: Hardware, a: A, p: Program, open: []const u1, path: []const u1) !i8 {
        const config = try h.settings(a, p);
        defer a.free(config);
        return h.scoreSettings(a, config, open, path);
    }

    /// Evaluate a choice and attach the chronological RAM trace, all
    /// sorted tags and the assignment on the previously fixed circuit.
    pub fn prove(h: Hardware, a: A, p: Program, open: []const u1, choices: []const Choice) !?Proof {
        var loaded = try p.load(a, h.layout, open);
        defer loaded.deinit();
        const m = loaded.machine;
        const g = try p.guesses(a, h.layout, choices);
        defer a.free(g);
        var q = try ram.execute(a, m, g, h.tag, h.cap.incidences) orelse return null;
        errdefer q.deinit();
        const sign = try q.check(a, m, g, h.tag, h.cap.incidences);
        var z = try cpu.compile(a, m, g, q.trace, h.tag, h.cap);
        defer z.deinit();
        if (try h.score(a, p, open, z.path) != sign) return error.InvalidCircuit;
        return .{ .allocator = a, .ram_proof = q, .path = try a.dupe(u1, z.path) };
    }
};

pub const Proof = struct {
    allocator: A,
    ram_proof: ram.Proof,
    path: []u1,

    pub fn deinit(v: *Proof) void {
        v.ram_proof.deinit();
        v.allocator.free(v.path);
        v.* = undefined;
    }
    pub fn check(v: Proof, a: A, h: Hardware, p: Program, open: []const u1, choices: []const Choice) !i8 {
        var loaded = try p.load(a, h.layout, open);
        defer loaded.deinit();
        const g = try p.guesses(a, h.layout, choices);
        defer a.free(g);
        const m = loaded.machine;
        const sign = try v.ram_proof.check(a, m, g, h.tag, h.cap.incidences);
        if (try h.score(a, p, open, v.path) != sign) return error.InvalidCircuit;
        // A different accepting branch may have the same sign. Verify
        // the wire assignment for this particular computation as well.
        var z = try cpu.compile(a, m, g, v.ram_proof.trace, h.tag, h.cap);
        defer z.deinit();
        if (!std.mem.eql(u1, v.path, z.path)) return error.UnrelatedPath;
        return sign;
    }
};
