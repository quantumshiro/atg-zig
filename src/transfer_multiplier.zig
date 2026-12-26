//! Exact choices of local radii and simultaneous multipliers in §16.
//! Roots and archimedean targets use closed disks with rational data.
const std = @import("std");
const math = std.math;
const alg = @import("algebra.zig");
const Q = alg.Rational;
const nf = @import("number_field.zig");
const ideal = @import("ideal.zig");
const local = @import("local_cover.zig");
const Disk = local.Disk;

const Rounding = enum { down, up };

/// Outward bounds for large *positive* integral powers. Each endpoint
/// represents m 2^(e−126) with 2^126 ≤ m < 2^127.
const Endpoint = struct {
    m: u128,
    e: u128,
    const unit: u128 = 1 << 126;

    fn mul(x: Endpoint, y: Endpoint, rounding: Rounding) Endpoint {
        const raw = @as(u256, x.m) * y.m;
        const extra = @as(u8, @intFromBool(raw >= 1 << 253));
        const k = 126 + extra;
        const offset: u256 = if (rounding == .down) 0 else (@as(u256, 1) << k) - 1;
        const m: u128 = @intCast((raw + offset) >> k);
        const e = x.e + y.e + extra;
        if (m == 2 * unit) return .{ .m = unit, .e = e + 1 };
        return .{ .m = m, .e = e };
    }

    fn power(p: u32, exponent: u64, rounding: Rounding) Endpoint {
        const log_p = math.log2_int(u32, p);
        var x = Endpoint{ .m = @as(u128, p) << (126 - @as(u7, log_p)), .e = log_p };
        var z = Endpoint{ .m = unit, .e = 0 };
        var k = exponent;
        while (k != 0) {
            if (k & 1 != 0) z = z.mul(x, rounding);
            k >>= 1;
            if (k != 0) x = x.mul(x, rounding);
        }
        return z;
    }
};

/// Smallest valuation level h whose ball |x|ᵥ ≤ p^(−h/e) lies in
/// |x|ᵥ ≤ 2^(bits/divisor). Works for positive and negative bits.
/// The binary search compares integer powers, without floating logs.
pub fn levelForBits(p: u32, e: u32, bits: i64, divisor: u32) !i32 {
    if (!alg.isPrime(p)) return error.NotPrime;
    if (e == 0 or divisor == 0) return error.InvalidParameter;
    const n = @as(u128, @abs(bits)) * e;
    if (p == 2) {
        const z = (n + (if (bits < 0) divisor - 1 else 0)) / divisor;
        const h: i128 = @intCast(z);
        return math.cast(i32, if (bits < 0) h else -h) orelse error.Overflow;
    }
    var lo: u64 = 0;
    var hi: u64 = @intCast(@min(n / divisor, @as(u128, math.maxInt(i32)) + 2));
    while (lo < hi) {
        const mid = lo + (hi - lo + 1) / 2;
        // For odd p the positive powers cannot equal powers of two.
        const exponent = mid * divisor;
        if (Endpoint.power(p, exponent, .down).e >= n) {
            hi = mid - 1;
        } else if (Endpoint.power(p, exponent, .up).e < n) {
            lo = mid;
        } else return error.InsufficientPrecision;
    }
    const k: i64 = @intCast(lo);
    return math.cast(i32, if (bits < 0) k + 1 else -k) orelse error.Overflow;
}

/// Smallest positive integer radius R satisfying R^degree ≥ target.
pub fn coveringRadius(target: Q, degree: usize) !Q {
    if (degree == 0 or target.den <= 0 or target.num <= 0) return error.InvalidParameter;
    const end: u128 = @intCast(@divFloor(target.num - 1, target.den) + 1);
    var low: u128 = 1;
    var high: u128 = end;
    while (low < high) {
        const mid = low + (high - low) / 2;
        const z = math.powi(u128, mid, degree) catch math.maxInt(u128);
        if (z < end) low = mid + 1 else high = mid;
    }
    return Q.int(@intCast(low));
}

pub fn Multiplier(comptime K: type) type {
    const n = K.degree;
    const L = ideal.Lattice(K);
    const Place = ideal.Place(K);
    const Problem = local.Problem(K);
    return struct {
        const Self = @This();
        order: K.Order,
        roots: [n]Disk,
        /// Embedding index. Its conjugate, if distinct, is also special.
        special: usize,
        /// Small radius at all unselected embeddings. The theorem
        /// takes 2^(−4tH), but smaller examples can use any positive value.
        radius: Q,
        /// Number of low bits in 2^q O_K.
        q: u32,

        pub fn modulus(self: Self) !K {
            if (self.q == 0) return error.InvalidParameter;
            return alg.Ops(K).pow(K.int(2), self.q);
        }

        /// The stronger requirement 2^q den(T)^t is valid both for
        /// pure powers and for correction terms involving integral Y.
        /// Pass powered entries with t=1 to use 2^q den(U) directly.
        pub fn base(self: Self, entries: []const K, t: u32) !L {
            if (entries.len == 0 or t == 0) return error.InvalidParameter;
            try self.order.validate();
            const den = try self.order.denominator(entries);
            const joint = try L.fromBasis(den.basis);
            return (try joint.pow(self.order, t)).scale(try self.modulus());
        }

        pub fn targets(self: Self) ![n]Disk {
            if (self.special >= n) return error.InvalidIndex;
            if (self.radius.den <= 0 or self.radius.num <= 0) return error.InvalidRadius;
            try local.isolate(K, self.roots);
            const root = self.roots[self.special];
            const partner = try root.conj();
            const center = try Q.init(1, if (root.eql(partner)) 1 else 2);
            var result: [n]Disk = @splat(.real(Q.zero, self.radius));
            result[self.special].center.re = center;
            for (self.roots, &result) |other, *target| {
                if (other.eql(partner)) {
                    target.center.re = center;
                    break;
                }
            } else return error.InvalidConjugate;
            return result;
        }

        /// A positive radius marks a selected embedding. Give both
        /// conjugate radii and leave the special place unselected.
        pub fn arch(self: Self, entries: []const K, t: u32, selected: [n]?Q) !Problem {
            var ts = try self.targets();
            var active = false;
            for (selected, &ts) |r, *target| if (r) |value| {
                if (target.center.re.num != 0) return error.SelectedSpecial;
                target.radius = value;
                active = true;
            };
            if (!active) return error.EmptySelection;
            for (self.roots, selected) |root, r| {
                const partner = try root.conj();
                for (self.roots, selected) |other, s| {
                    if (other.eql(partner) and std.meta.eql(r, s)) break;
                } else return error.InvalidConjugate;
            }
            const problem = Problem{ .order = self.order, .roots = self.roots, .targets = ts, .base = try self.base(entries, t) };
            _ = try problem.validate();
            return problem;
        }

        pub const Finite = struct {
            problem_data: Problem,
            selected: [n]Place.Ball,
            count: usize,
            weight: Q,

            /// The returned problem borrows selected from this object.
            pub fn problem(f: *const Finite) Problem {
                var data = f.problem_data;
                data.finite = f.selected[0..f.count];
                return data;
            }
        };

        /// Allow |ξ|ᵥ ≤ 2^(Qbits/3) on the specified prime ideals.
        /// Preserve the joint denominator ideal at every other place.
        pub fn prime(self: Self, entries: []const K, t: u32, places: []const Place, Qbits: u32) !Finite {
            if (places.len == 0) return error.EmptySelection;
            if (places.len > n) return error.TooManyPlaces;
            var data = Finite{
                .problem_data = .{ .order = self.order, .roots = self.roots, .targets = try self.targets(), .base = try self.base(entries, t) },
                .selected = undefined,
                .count = places.len,
                .weight = Q.zero,
            };
            for (places, data.selected[0..data.count]) |v, *ball| {
                if (v.p != places[0].p) return error.DifferentPrimes;
                const checked = try Place.init(v.order, v.ideal, v.p);
                if (checked.e != v.e or checked.f != v.f) return error.InvalidPlace;
                const h = try levelForBits(v.p, v.e, Qbits, 3);
                ball.* = .{ .place = v, .center = K.zero, .level = h };
                data.weight = try data.weight.add(try v.weight());
            }
            _ = try data.problem().validate();
            return data;
        }

        /// Prove divisibility before the trace, over the supplied order.
        pub fn verifyIntegral(self: Self, entries: []const K) !void {
            try self.order.validate();
            const step = try self.modulus();
            for (entries) |x| if (!try self.order.contains(try x.div(step))) return error.NotIntegralMultiple;
        }
    };
}

test "exact rounding of finite radii for small and large precisions" {
    const t = std.testing;
    for ([_]u32{ 2, 3, 5, 17, 65537 }) |p| {
        for ([_]u32{ 1, 2, 4 }) |e| {
            for ([_]u32{ 1, 3 }) |divisor| {
                for (0..48) |bits| {
                    const cap = @as(u256, 1) << @intCast(e * bits);
                    const step = try math.powi(u256, p, divisor);
                    var y: u256 = 1;
                    var k: i32 = 0;
                    while (y <= cap / step) : (k += 1) y *= step;
                    const b: i64 = @intCast(bits);
                    try t.expectEqual(-k, try levelForBits(p, e, b, divisor));
                    try t.expectEqual(k + @as(i32, @intFromBool(y != cap)), try levelForBits(p, e, -b, divisor));
                }
            }
        }
    }
    try t.expectEqual(-630929753, try levelForBits(3, 1, 1000000000, 1));
    try t.expectEqual(630929754, try levelForBits(3, 1, -1000000000, 1));
    try t.expectEqual(math.minInt(i32), try levelForBits(2, 1, 2147483648, 1));
    try t.expectError(error.Overflow, levelForBits(2, 1, -2147483648, 1));
    try t.expectError(error.Overflow, levelForBits(5, math.maxInt(u32), math.maxInt(i64), 1));
    try t.expectError(error.InvalidParameter, levelForBits(2, 1, 100, 0));
    try t.expectError(error.NotPrime, levelForBits(6, 1, 100, 3));
    try t.expectEqual(Q.int(5), try coveringRadius(try Q.init(33, 2), 2));
    try t.expectEqual(Q.int(4), try coveringRadius(Q.int(64), 3));
    try t.expectEqual(Q.one, try coveringRadius(try Q.init(1, 900), 2));
}

test "archimedean multiplier uses the special center and the joint denominator" {
    const t = std.testing;
    const K = nf.NumberField(&.{ -2, 0 });
    const M = Multiplier(K);
    const r = try Q.init(1, 10000);
    const x = try Q.init(1414213562, 1000000000);
    const order = K.Order.power;
    const m = M{ .order = order, .roots = .{ .real(x, r), .real(try x.neg(), r) }, .special = 0, .radius = try Q.init(1, 16), .q = 2 };
    const problem = try m.arch(&.{K.one}, 2, .{ null, Q.int(64) });
    const answer = try problem.solve(2000);
    try problem.verify(answer);
    try m.verifyIntegral(&.{answer.value});
    try t.expect(answer.value.eql(try K.int(-16).add(try K.generator.mul(K.int(12)))));
    const half = try K.one.div(K.int(2));
    const base = try m.base(&.{ K.one, half }, 3);
    try t.expect(base.eql(try (try ideal.Lattice(K).fromOrder(order)).scale(K.int(32))));
    try t.expectError(error.NotIntegralMultiple, m.verifyIntegral(&.{K.int(2)}));
    try t.expectError(error.SelectedSpecial, m.arch(&.{K.one}, 1, .{ Q.one, null }));
    try t.expectError(error.EmptySelection, m.arch(&.{K.one}, 1, .{ null, null }));
}

test "finite multiplier, complex special pair, ramification and split conjugates" {
    const t = std.testing;
    const K = nf.NumberField(&.{ 1, 0 });
    const order = K.Order.power;
    const unit = try ideal.Lattice(K).fromOrder(order);
    const P = ideal.Place(K);
    const v = try P.init(order, try unit.scale(try K.int(2).add(K.generator)), 5);
    const w = try P.init(order, try unit.scale(try K.int(2).sub(K.generator)), 5);
    const two = try P.init(order, try unit.scale(try K.one.add(K.generator)), 2);
    const root = Disk{ .center = .{ .re = Q.zero, .im = Q.one } };
    const m = Multiplier(K){ .order = order, .roots = .{ root, try root.conj() }, .special = 1, .radius = try Q.init(1, 16), .q = 2 };
    const den = try K.one.div(K.int(5));
    const at_two = try m.prime(&.{K.one}, 1, &.{two}, 18);
    try t.expectEqual(-12, at_two.selected[0].level);
    const witness = try at_two.problem().solve(20);
    try t.expect(witness.threshold.sufficient());
    try t.expectEqual(try K.one.div(K.int(2)), witness.value);
    const both = try m.prime(&.{den}, 1, &.{ v, w }, 28);
    try t.expectEqual(Q.one, both.weight);
    const solution = try both.problem().solve(20);
    try t.expect(solution.threshold.sufficient());
    try both.problem().verify(solution);
    const one = try m.prime(&.{den}, 2, &.{v}, 28);
    const coset = try one.problem().validate();
    try t.expectEqual(-4, try v.idealValuation(coset.ideal));
    try t.expectEqual(2, try w.idealValuation(coset.ideal));
    try t.expectEqual(4, try two.idealValuation(coset.ideal));
    try t.expectError(error.DuplicatePlace, m.prime(&.{den}, 1, &.{ v, v }, 28));
    try t.expectError(error.DifferentPrimes, m.prime(&.{den}, 1, &.{ two, v }, 28));
    var wrong = v;
    wrong.e += 1;
    try t.expectError(error.InvalidPlace, m.prime(&.{den}, 1, &.{wrong}, 28));
}
