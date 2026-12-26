//! Deterministic small-bias lists for the binary shear in (10.6).
//! Bias is verified against all nonconstant Walsh characters. Repeated
//! entries represent distinct equally likely choices.
const std = @import("std");
const math = std.math;
const A = std.mem.Allocator;
const t = std.testing;

pub fn limit(size: usize, r: usize) !usize {
    if (size == 0 or !math.isPowerOfTwo(size) or r < 2) return error.InvalidParameter;
    const h: u256 = @ctz(size);
    return @intCast(@min(size, 6 * @as(u256, r) * r * (h + 1)));
}

fn minus(x: usize, i: usize) bool {
    return @popCount(x & i) % 2 == 1;
}

/// Unnormalized Walsh transform of a histogram of field elements.
pub fn spectrum(f: []i128) !void {
    if (f.len == 0 or !math.isPowerOfTwo(f.len)) return error.InvalidLength;
    var w: usize = 1;
    while (w < f.len) : (w *= 2) {
        var start: usize = 0;
        while (start < f.len) : (start += 2 * w) {
            for (start..start + w) |i| {
                const x = f[i];
                const y = f[i + w];
                f[i] = try math.add(i128, x, y);
                f[i + w] = try math.sub(i128, x, y);
            }
        }
    }
}

/// Account for both signs in one transform. The zero-frequency entry
/// is the number of samples, including repeated entries.
pub fn verify(a: A, size: usize, r: usize, values: []const usize) !usize {
    const n = try limit(size, r);
    if (values.len == 0 or values.len > n) return error.InvalidLength;
    const f = try a.alloc(i128, size);
    defer a.free(f);
    @memset(f, 0);
    for (values) |x| {
        if (x >= size) return error.InvalidSymbol;
        f[x] += 1;
    }
    try spectrum(f);
    var max: u128 = 0;
    for (f[1..]) |x| max = @max(max, @abs(x));
    if (max * r > values.len) return error.ExcessBias;
    return @intCast(max);
}

fn plus(dst: []u64, src: []const u64) !void {
    var carry: u128 = 0;
    for (dst, src) |*p, v| {
        const d = carry + v + p.*;
        p.* = @truncate(d);
        carry = d >> 64;
    }
    if (carry != 0) return error.Overflow;
}

fn times(dst: []u64, factor: u64) !void {
    var carry: u128 = 0;
    for (dst) |*p| {
        const d = carry + @as(u128, p.*) * factor;
        p.* = @truncate(d);
        carry = d >> 64;
    }
    if (carry != 0) return error.Overflow;
}

fn greater(x: []const u64, y: []const u64) bool {
    var j = x.len;
    while (j > 0) {
        j -= 1;
        if (x[j] != y[j]) return x[j] > y[j];
    }
    return false;
}

pub const Advice = struct {
    allocator: A,
    size: usize,
    r: usize,
    /// Null represents the full set in increasing order.
    data: ?[]usize,
    peak: usize,

    pub fn deinit(p: *Advice) void {
        if (p.data) |v| p.allocator.free(v);
        p.* = undefined;
    }

    pub fn count(p: Advice) usize {
        return if (p.data) |v| v.len else p.size;
    }

    pub fn get(p: Advice, i: usize) !usize {
        if (i >= p.count()) return error.InvalidIndex;
        return if (p.data) |v| v[i] else i;
    }

    pub fn check(p: Advice, a: A) !void {
        const n = try limit(p.size, p.r);
        if (p.data) |v| {
            if (try verify(a, p.size, p.r, v) != p.peak) return error.InvalidPeak;
        } else if (p.peak != 0 or n != p.size) return error.InvalidLength;
    }

    /// Use exact integer weights with common denominator (2R)^j.
    /// Each character is charged when its highest set bit is chosen.
    /// This makes the weighted sum for that group nonpositive.
    pub fn init(a: A, size: usize, r: usize) !Advice {
        const n = try limit(size, r);
        if (n == size) return .{ .allocator = a, .size = size, .r = r, .data = null, .peak = 0 };
        const h: usize = @ctz(size);
        const base: u64 = 2 * r;
        const bits = try math.add(usize, h + 1, try math.mul(usize, n, 1 + @as(usize, math.log2_int(u64, base + 1))));
        const limbs = try math.divCeil(usize, bits, 64);
        const block = try math.mul(usize, limbs, size);
        const weights = try a.alloc(u64, try math.mul(usize, block, 2));
        defer a.free(weights);
        @memset(weights, 0);
        for (1..size) |i| {
            weights[limbs * i] = 1;
            weights[block + limbs * i] = 1;
        }
        const counts = try a.alloc(isize, size);
        defer a.free(counts);
        @memset(counts, 0);
        const v = try a.alloc(usize, n);
        defer a.free(v);
        const pos = weights[0..limbs];
        const neg = weights[block..][0..limbs];
        for (v, 0..) |*slot, j| {
            var x: usize = 0;
            var z: usize = 1;
            while (z < size) : (z *= 2) {
                @memset(pos, 0);
                @memset(neg, 0);
                for (z..2 * z) |i| {
                    const left = weights[i * limbs ..][0..limbs];
                    const right = weights[block + i * limbs ..][0..limbs];
                    const flip = minus(i, x);
                    try plus(pos, if (flip) right else left);
                    try plus(neg, if (flip) left else right);
                }
                if (greater(pos, neg)) x |= z;
            }
            slot.* = x;
            var peak: usize = 0;
            for (1..size) |i| {
                const flip = minus(i, x);
                counts[i] += if (flip) @as(isize, -1) else 1;
                peak = @max(peak, @abs(counts[i]));
                try times(weights[i * limbs ..][0..limbs], if (flip) base - 1 else base + 1);
                try times(weights[block + i * limbs ..][0..limbs], if (flip) base + 1 else base - 1);
            }
            if (@as(u128, peak) * r <= j + 1) {
                const active = v[0 .. j + 1];
                if (try verify(a, size, r, active) != peak) return error.InvalidPeak;
                return .{ .allocator = a, .size = size, .r = r, .data = try a.dupe(usize, active), .peak = peak };
            }
        }
        return error.ExcessBias;
    }
};

test "unbiased fallback, shortened lists and independent Fourier checks" {
    const a = t.allocator;
    for ([_]usize{ 1, 2, 8, 64, 256, 512, 1024, 2048 }) |size| {
        const r: usize = if (size > 1024) 4 else 2;
        var p = try Advice.init(a, size, r);
        defer p.deinit();
        try p.check(a);
        try t.expect(p.count() <= try limit(size, r));
        if (size >= 256) try t.expect(p.count() < size);
        try t.expectError(error.InvalidIndex, p.get(p.count()));
        var peak: usize = 0;
        for (1..size) |mask| {
            var sum: i128 = 0;
            for (0..p.count()) |i| sum += if (minus(mask, try p.get(i))) @as(i128, -1) else 1;
            peak = @max(peak, @as(usize, @intCast(@abs(sum))));
        }
        try t.expectEqual(peak, p.peak);
        if (size == 256) {
            var q = try Advice.init(a, size, r);
            defer q.deinit();
            try t.expectEqualSlices(usize, p.data.?, q.data.?);
        }
    }
    try t.expectError(error.ExcessBias, verify(a, 256, 2, &.{ 1, 1, 1 }));
    try t.expectError(error.InvalidParameter, limit(0, 2));
    try t.expectError(error.InvalidParameter, limit(3, 2));
    try t.expectError(error.InvalidSymbol, verify(a, 256, 2, &.{256}));
}

test "Walsh transform squared is the order times the original histogram" {
    var h = [_]i128{ 3, 2, 1, 4, 2, 5, 1, 1 };
    const before = h;
    try spectrum(&h);
    try spectrum(&h);
    for (h, before) |z, x| try t.expectEqual(8 * x, z);
}
