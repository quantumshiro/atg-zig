//! Uniform exact tag stage. One common CPU shape is reused for every
//! cell of every descriptor. A boundary splits the CPU input image into
//! genuine open pins and fixed binary settings.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const core = @import("island_ram_machine.zig");
const hw = @import("island_ram_hardware.zig");
const rtl = @import("routing.zig");
const tag = @import("tag_net.zig");
const stage_api = @import("stage.zig");
const Choice = @import("island_ram_plan.zig").Choice;
const Sum = @import("wide.zig").Sum;

pub const Descriptor = struct {
    /// One sequential program per cell, in block order.
    programs: []const core.Program,
    /// Original elementary factor label at each successive block slot.
    order: []const usize,
    exponent: i64,
    negative: bool = false,

    pub fn common(rows: []const Descriptor) !core.Layout {
        if (rows.len == 0) return error.InvalidShape;
        var x = try core.Layout.common(rows[0].programs);
        for (rows[1..]) |r| {
            if (r.programs.len != rows[0].programs.len) return error.InvalidShape;
            for (r.programs) |p| try x.include(p);
        }
        return x;
    }
    fn check(d: Descriptor, a: A, factors: usize, cells: usize) !void {
        if (d.programs.len != cells or d.order.len != factors) return error.InvalidShape;
        const mask = try @import("layout.zig").mask(a, factors, d.order);
        defer a.free(mask);
    }
};

pub const Stage = struct {
    arena: std.heap.ArenaAllocator,
    hardware: hw.Hardware,
    stage: stage_api.Stage,
    descriptors: []const stage_api.WideDescriptor,

    pub fn deinit(s: *Stage) void {
        s.hardware.deinit();
        s.arena.deinit();
        s.* = undefined;
    }

    /// On success consumes h. The net is unchanged, even when two
    /// descriptor rows use entirely different programs in a given cell.
    pub fn bind(a: A, h: *hw.Hardware, rows: []const Descriptor, pins_per_factor: usize) !Stage {
        try h.validate(a);
        const width = h.layout.pins;
        if (pins_per_factor == 0 or width % pins_per_factor != 0 or rows.len == 0)
            return error.InvalidShape;
        const slots = width / pins_per_factor;
        const cells = rows[0].programs.len;
        if (!math.isPowerOfTwo(slots) or !math.isPowerOfTwo(cells)) return error.InvalidShape;
        const factors = try math.mul(usize, slots, cells);
        _ = try math.mul(usize, width, cells);
        const stride = h.block.settings.len;
        const config = try math.mul(usize, stride, cells);
        var arena = std.heap.ArenaAllocator.init(a);
        errdefer arena.deinit();
        const mem = arena.allocator();
        const out = try mem.alloc(stage_api.WideDescriptor, rows.len);
        for (rows, out) |r, *d| {
            try r.check(a, factors, cells);
            const bits = try mem.alloc(u1, config);
            for (r.programs, 0..) |p, i| {
                const fixed = try h.settings(a, p);
                defer a.free(fixed);
                @memcpy(bits[i * stride ..][0..stride], fixed);
            }
            d.* = .{ .exponent = r.exponent, .negative = r.negative, .order = try mem.dupe(usize, r.order), .settings = bits };
        }
        const s = Stage{ .arena = arena, .hardware = h.*, .stage = .{ .factors = factors, .pins_per_factor = pins_per_factor, .block = h.block }, .descriptors = out };
        h.* = undefined;
        return s;
    }

    pub fn compile(a: A, rows: []const Descriptor, pins_per_factor: usize, call: rtl.Tag, cap: tag.Budget) !Stage {
        const l = try Descriptor.common(rows);
        var h = try l.hardware(a, call, cap);
        errdefer h.deinit();
        return bind(a, &h, rows, pins_per_factor);
    }

    fn cellCount(s: Stage) !usize {
        const slots = s.hardware.layout.pins;
        const p = s.stage.pins_per_factor;
        if (p == 0 or slots == 0 or slots % p != 0 or !math.isPowerOfTwo(slots / p) or
            !math.isPowerOfTwo(s.stage.factors) or s.stage.factors < slots / p) return error.InvalidShape;
        return s.stage.factors / (slots / p);
    }

    fn checkRow(s: Stage, a: A, id: usize, r: Descriptor) !void {
        if (id >= s.descriptors.len) return error.InvalidDescriptor;
        const n = try s.cellCount();
        try r.check(a, s.stage.factors, n);
        const d = s.descriptors[id];
        const stride = s.hardware.block.settings.len;
        if (d.settings.len != try math.mul(usize, n, stride) or !std.mem.eql(usize, d.order, r.order) or
            d.exponent != r.exponent or d.negative != r.negative) return error.InvalidDescriptor;
        for (r.programs, 0..) |p, i| {
            const bits = try s.hardware.settings(a, p);
            defer a.free(bits);
            if (!std.mem.eql(u1, bits, d.settings[i * stride ..][0..stride])) return error.InvalidDescriptor;
        }
    }
    pub fn verify(s: Stage, a: A, rows: []const Descriptor) !void {
        const h = s.hardware;
        try h.validate(a);
        if (!std.meta.eql(s.stage.block, h.block) or rows.len == 0 or rows.len != s.descriptors.len)
            return error.InvalidStage;
        for (rows, 0..) |r, i| try s.checkRow(a, i, r);
    }

    fn gather(s: Stage, id: usize, cell: usize, open: []const u1, out: []u1) !void {
        const p = s.stage.pins_per_factor;
        const n = try s.cellCount();
        if (id >= s.descriptors.len or cell >= n or out.len != s.hardware.layout.pins or
            open.len != try math.mul(usize, s.stage.factors, p)) return error.InvalidPinCount;
        const slots = out.len / p;
        const order = s.descriptors[id].order;
        if (order.len != s.stage.factors) return error.InvalidDescriptor;
        for (order[cell * slots ..][0..slots], 0..) |k, i| {
            if (k >= s.stage.factors) return error.InvalidOrder;
            @memcpy(out[i * p ..][0..p], open[k * p ..][0..p]);
        }
    }

    /// Produce one physical assignment per cell on a chosen branch.
    /// The outer exponent stays in the descriptor, never in RAM.
    pub fn prove(s: Stage, a: A, id: usize, r: Descriptor, open: []const u1, choices: []const []const Choice) !?Trace {
        try s.checkRow(a, id, r);
        if (choices.len != r.programs.len) return error.InvalidChoice;
        const input = try a.alloc(u1, s.hardware.layout.pins);
        defer a.free(input);
        const proofs = try a.alloc(hw.Proof, r.programs.len);
        var made: usize = 0;
        var keep = false;
        defer if (!keep) {
            for (proofs[0..made]) |*v| v.deinit();
            a.free(proofs);
        };
        var sign: i8 = if (r.negative) -1 else 1;
        for (r.programs, choices, proofs, 0..) |p, picks, *w, i| {
            try s.gather(id, i, open, input);
            w.* = try s.hardware.prove(a, p, input, picks) orelse return null;
            made += 1;
            sign *= w.ram_proof.trace.sign;
        }
        keep = true;
        return .{ .allocator = a, .cells = proofs, .sign = sign, .exponent = r.exponent };
    }

    /// Evaluate a single exterior entry by distributing over independent
    /// choices. The budget counts executions in time slots. Equal terms
    /// with opposite signs cancel in value but both count in surviving.
    pub fn entry(s: Stage, a: A, rows: []const Descriptor, open: []const u1, max_steps: u128) !Entry {
        try s.verify(a, rows);
        const input = try a.alloc(u1, s.hardware.layout.pins);
        defer a.free(input);
        var out = Entry{ .allocator = a };
        errdefer out.deinit();
        for (rows, 0..) |r, id| {
            var value = try Sum.fromInt(a, @as(u8, 1));
            defer value.deinit(a);
            var count = try Sum.fromInt(a, @as(u8, 1));
            defer count.deinit(a);
            for (r.programs, 0..) |p, i| {
                try s.gather(id, i, open, input);
                const z = try p.contract(a, input, max_steps - out.work);
                out.work += z.work;
                try multiply(a, &value, z.value);
                try multiply(a, &count, z.surviving);
            }
            try out.value.appendShifted(a, value, r.exponent, r.negative);
            try out.surviving.append(a, count, false);
        }
        return out;
    }
};

fn multiply(a: A, x: *Sum, t: anytype) !void {
    var y = try Sum.fromInt(a, t);
    defer y.deinit(a);
    const z = try x.mul(a, y);
    x.deinit(a);
    x.* = z;
}

pub const Entry = struct {
    allocator: A,
    value: Sum = .{},
    surviving: Sum = .{},
    work: u128 = 0,

    pub fn deinit(e: *Entry) void {
        e.value.deinit(e.allocator);
        e.surviving.deinit(e.allocator);
        e.* = undefined;
    }
};

pub const Trace = struct {
    allocator: A,
    cells: []hw.Proof,
    sign: i8,
    exponent: i64,

    pub fn deinit(v: *Trace) void {
        for (v.cells) |*w| w.deinit();
        v.allocator.free(v.cells);
        v.* = undefined;
    }
    pub fn check(v: Trace, a: A, s: Stage, id: usize, r: Descriptor, open: []const u1, choices: []const []const Choice) !void {
        try s.checkRow(a, id, r);
        if (choices.len != r.programs.len or choices.len != v.cells.len) return error.InvalidChoice;
        const input = try a.alloc(u1, s.hardware.layout.pins);
        defer a.free(input);
        var sign: i8 = if (r.negative) -1 else 1;
        for (r.programs, choices, v.cells, 0..) |p, picks, w, i| {
            try s.gather(id, i, open, input);
            sign *= try w.check(a, s.hardware, p, input, picks);
        }
        if (sign != v.sign or r.exponent != v.exponent) return error.InvalidStage;
    }
};
