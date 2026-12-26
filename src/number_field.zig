//! Arithmetic in a power basis and in a user-supplied integral basis (§16.2).
//! The polynomial must be irreducible for field semantics. The quotient-ring
//! operations still work for reducible inputs, but nonunits have no inverse.
const std = @import("std");
const alg = @import("algebra.zig");
const Q = alg.Rational;
const C = alg.Complex;
const R = alg.Ops(C);
const Error = alg.Error;
const math = std.math;
const Z = alg.Ops(i128);

fn wide(a: i128, b: i128, c: i128) Error!i128 {
    return math.cast(i128, @as(i256, a) - @as(i256, b) * c) orelse error.Overflow;
}
fn lcm(a: i128, b: i128) Error!i128 {
    return Z.mul(@divExact(a, @as(i128, @intCast(math.gcd(@abs(a), @abs(b))))), b);
}

/// Field defined by X^d + sum_i low[i] X^i, low-degree coefficient first.
pub fn NumberField(comptime low: []const i128) type {
    const n = low.len;
    if (n == 0) @compileError("a monic polynomial of positive degree is required");
    const Vector = [n]Q;
    const Square = [n]Vector;
    return struct {
        const K = @This();
        pub const degree = n;
        /// Leading coefficient one is implicit.
        pub const defining_coefficients = low;
        pub const zero: K = .{ .coeff = @splat(Q.zero) };
        pub const one = int(1);
        pub const generator = one.timesX() catch @compileError("generator does not fit in Rational");
        pub const power_basis = blk: {
            var b: [n]K = @splat(zero);
            for (0..n) |i| b[i].coeff[i] = Q.one;
            break :blk b;
        };
        coeff: Vector,

        pub fn int(z: i128) K {
            return rational(Q.int(z));
        }
        pub fn rational(q: Q) K {
            var a = zero;
            a.coeff[0] = q;
            return a;
        }
        pub fn eql(x: K, y: K) bool {
            for (x.coeff, y.coeff) |a, b| if (!a.eql(b)) return false;
            return true;
        }
        pub fn add(x: K, y: K) Error!K {
            var z: K = undefined;
            for (&z.coeff, x.coeff, y.coeff) |*c, a, b| c.* = try a.add(b);
            return z;
        }
        pub fn sub(x: K, y: K) Error!K {
            var z: K = undefined;
            for (&z.coeff, x.coeff, y.coeff) |*c, a, b| c.* = try a.sub(b);
            return z;
        }
        pub fn neg(x: K) Error!K {
            return zero.sub(x);
        }
        pub fn scale(x: K, t: Q) Error!K {
            var z: K = undefined;
            for (&z.coeff, x.coeff) |*c, a| c.* = try a.mul(t);
            return z;
        }
        fn timesX(x: K) Error!K {
            var z: K = undefined;
            for (&z.coeff, low, 0..) |*c, f, i| {
                const a = if (i == 0) Q.zero else x.coeff[i - 1];
                c.* = try a.sub(try x.coeff[n - 1].mul(Q.int(f)));
            }
            return z;
        }
        pub fn mul(x: K, y: K) Error!K {
            var z = zero;
            var i: usize = n;
            while (i > 0) {
                i -= 1;
                z = try (try z.timesX()).add(try x.scale(y.coeff[i]));
            }
            return z;
        }
        /// Row-major matrix of multiplication by x in the power basis.
        pub fn multiplication(x: K) Error!Square {
            var m: Square = undefined;
            var col = x;
            for (0..n) |j| {
                for (0..n) |i| m[i][j] = col.coeff[i];
                if (j + 1 < n) col = try col.timesX();
            }
            return m;
        }
        pub fn trace(x: K) Error!Q {
            var tr = Q.zero;
            var col = x;
            for (0..n) |i| {
                tr = try tr.add(col.coeff[i]);
                if (i + 1 < n) col = try col.timesX();
            }
            return tr;
        }
        const Linear = struct { determinant: Q, solution: Vector };
        fn solve(m: Square, rhs: Vector) Error!Linear {
            var a = m;
            var b = rhs;
            var det = Q.one;
            for (0..n) |j| {
                var p = j;
                while (p < n and a[p][j].num == 0) p += 1;
                if (p == n) return .{ .determinant = Q.zero, .solution = @splat(Q.zero) };
                if (p != j) {
                    std.mem.swap(Vector, &a[p], &a[j]);
                    std.mem.swap(Q, &b[p], &b[j]);
                    det = try det.neg();
                }
                const diag = a[j][j];
                det = try det.mul(diag);
                for (a[j][j..]) |*v| v.* = try v.div(diag);
                b[j] = try b[j].div(diag);
                for (0..n) |i| if (i != j) {
                    const f = a[i][j];
                    if (f.num == 0) continue;
                    for (a[i][j..], a[j][j..]) |*v, t| v.* = try v.sub(try f.mul(t));
                    b[i] = try b[i].sub(try f.mul(b[j]));
                };
            }
            return .{ .determinant = det, .solution = b };
        }
        /// Exact trace-dual basis, ordered so Tr(dual[i]*basis[j]) is δij.
        pub fn traceDual(basis: [n]K) ![n]K {
            var m: Square = undefined;
            for (basis, 0..) |x, i| for (power_basis, 0..) |y, j| {
                m[i][j] = try (try x.mul(y)).trace();
            };
            var dual: [n]K = undefined;
            for (&dual, 0..) |*v, i| {
                var rhs: Vector = @splat(Q.zero);
                rhs[i] = Q.one;
                const lin = try solve(m, rhs);
                if (lin.determinant.num == 0) return error.SingularBasis;
                v.* = .{ .coeff = lin.solution };
                for (basis, rhs) |x, b| if (!(try (try x.mul(v.*)).trace()).eql(b)) return error.InvalidBasis;
            }
            return dual;
        }

        pub fn norm(x: K) Error!Q {
            return (try solve(try x.multiplication(), @splat(Q.zero))).determinant;
        }
        pub fn div(x: K, y: K) Error!K {
            const v = try solve(try y.multiplication(), x.coeff);
            if (v.determinant.num == 0) return error.DivisionByZero;
            return .{ .coeff = v.solution };
        }
        /// Evaluate in an embedding specified by the image of X.
        pub fn at(x: K, root: C) Error!C {
            var v = R.zero;
            var i: usize = n;
            while (i > 0) {
                i -= 1;
                v = try R.add(try R.mul(v, root), C.init(x.coeff[i].toFloat(), 0));
            }
            return v;
        }
        /// Check reconstruction of all coefficients, including root multiplicity.
        pub fn embeddings(roots: [n]C, tolerance: f64) !Embeddings {
            if (!math.isFinite(tolerance) or tolerance < 0) return error.InvalidTolerance;
            var p: [n + 1]C = @splat(R.zero);
            p[0] = R.one;
            for (roots, 0..) |r, i| {
                _ = try R.check(r);
                for (roots[0..i]) |other| if (R.eql(r, other)) return error.DuplicateRoot;
                var j = i + 1;
                while (j > 0) : (j -= 1) p[j] = try R.sub(p[j - 1], try R.mul(r, p[j]));
                p[0] = try R.neg(try R.mul(r, p[0]));
            }
            for (low, p[0..n]) |f, z| {
                const c: f64 = @floatFromInt(f);
                if (R.abs(try R.sub(z, .init(c, 0))) > tolerance * @max(1, @abs(c))) return error.InvalidEmbedding;
            }
            return .{ .roots = roots };
        }
        pub const Embeddings = struct {
            roots: [n]C,
            pub fn images(self: Embeddings, x: K) Error![n]C {
                var out: [n]C = undefined;
                for (self.roots, &out) |r, *z| z.* = try x.at(r);
                return out;
            }
            pub fn archimedean(self: Embeddings, xs: []const K) !f64 {
                var m: f64 = 1;
                for (xs) |x| for (try self.images(x)) |t| {
                    m = @max(m, R.abs(t));
                };
                return @log2(try alg.Ops(f64).check(m));
            }
        };

        /// An order given by a full Z-basis. Use the maximal order to obtain
        /// the absolute discriminant and size in (16.4).
        pub const Order = struct {
            basis: [n]K,
            pub const power: Order = .{ .basis = power_basis };
            pub fn coordinates(self: Order, x: K) !Vector {
                var a: Square = undefined;
                for (self.basis, 0..) |v, j| for (v.coeff, 0..) |c, i| {
                    a[i][j] = c;
                };
                const u = try solve(a, x.coeff);
                if (u.determinant.num == 0) return error.SingularBasis;
                return u.solution;
            }
            pub fn contains(self: Order, x: K) !bool {
                for (try self.coordinates(x)) |c| if (c.den != 1) return false;
                return true;
            }
            pub fn validate(self: Order) !void {
                if (!try self.contains(one)) return error.InvalidOrder;
                for (self.basis, 0..) |x, i| for (self.basis[i..]) |y| {
                    if (!try self.contains(try x.mul(y))) return error.InvalidOrder;
                };
            }
            pub fn discriminant(self: Order) !Q {
                var a: Square = undefined;
                for (self.basis, 0..) |x, i| for (self.basis, 0..) |y, j| {
                    a[i][j] = try (try x.mul(y)).trace();
                };
                return (try solve(a, @splat(Q.zero))).determinant;
            }

            /// Basis columns of {y in O | y*xs ⊆ O}. Each coefficient of
            /// y*x contributes one rational linear congruence on the lattice.
            pub fn denominator(self: Order, xs: []const K) !Ideal {
                try self.validate();
                var l: Ideal = .{ .basis = self.basis, .log_index = 0 };
                for (xs) |x| {
                    for (0..n) |k| {
                        var row: Vector = undefined;
                        for (l.basis, 0..) |b, j| row[j] = (try self.coordinates(try b.mul(x)))[k];
                        try l.impose(row);
                    }
                }
                return l;
            }
            pub fn size(self: Order, roots: Embeddings, xs: []const K) !f64 {
                const l = try self.denominator(xs);
                return try roots.archimedean(xs) + l.log_index / @as(f64, n);
            }
        };
        pub const Ideal = struct {
            basis: [n]K,
            log_index: f64,
            fn impose(self: *Ideal, row: Vector) !void {
                var d: i128 = 1;
                for (row) |x| d = try lcm(d, x.den);
                if (d == 1) return;
                var u: [n]i128 = undefined;
                for (row, &u) |x, *v| v.* = @mod(x.num, x.den) * @divExact(d, x.den);
                // Euclidean column operations make the functional (g,0,...).
                for (1..n) |j| {
                    while (u[j] != 0) {
                        const q = @divTrunc(u[0], u[j]);
                        const r = @rem(u[0], u[j]);
                        const t = try self.basis[0].sub(try self.basis[j].scale(Q.int(q)));
                        self.basis[0] = self.basis[j];
                        self.basis[j] = t;
                        u[0] = u[j];
                        u[j] = r;
                    }
                }
                const idx = @divExact(d, @as(i128, @intCast(math.gcd(@abs(u[0]), @abs(d)))));
                self.basis[0] = try self.basis[0].scale(Q.int(idx));
                self.log_index += @log2(@as(f64, @floatFromInt(idx)));
            }
        };
    };
}

/// Additive valuation on Q, with +infinity represented by null.
pub fn valuation(x: Q, p: u32) !?i32 {
    if (!alg.isPrime(p)) return error.NotPrime;
    if (x.num == 0) return null;
    var n = @abs(x.num);
    var d = @abs(x.den);
    var v: i32 = 0;
    while (n % p == 0) : (n /= p) v += 1;
    while (d % p == 0) : (d /= p) v -= 1;
    return v;
}
pub fn logAbsP(x: Q, p: u32) !f64 {
    const v = try valuation(x, p) orelse return -math.inf(f64);
    return -@as(f64, @floatFromInt(v)) * @log2(@as(f64, @floatFromInt(p)));
}
pub fn denominatorQ(xs: []const Q) Error!i128 {
    var d: i128 = 1;
    for (xs) |x| d = try lcm(d, x.den);
    return d;
}
pub fn sizeQ(xs: []const Q) Error!f64 {
    var max: f64 = 1;
    for (xs) |x| max = @max(max, @abs(x.toFloat()));
    return @log2(max) + @log2(@as(f64, @floatFromInt(try denominatorQ(xs))));
}

/// Gives y ≡ x (mod Z_p) and y ∈ Z_l for l ≠ p. The fractional part
/// in [0,1) is unique. Only finite rational local targets are needed.
pub fn principalPart(x: Q, p: u32) !Q {
    if (!alg.isPrime(p)) return error.NotPrime;
    var a = x.den;
    while (@rem(a, p) == 0) a = @divExact(a, p);
    const d = @divExact(x.den, a);
    if (d == 1) return Q.zero;
    var b = d;
    var s: i128 = 1;
    var t: i128 = 0;
    while (b != 0) {
        const q = @divTrunc(a, b);
        const r = @rem(a, b);
        a = b;
        b = r;
        const next = try wide(s, q, t);
        s = t;
        t = next;
    }
    return Q.init(@intCast(@mod(@as(i256, x.num) * s, d)), d);
}
pub const LocalTarget = struct { p: u32, value: Q };
/// Solve simultaneous rational p-adic congruences with errors in step*Z_p
/// (target 0 at omitted primes), choosing the nearest point to the real center.
pub fn lift(step: Q, targets: []const LocalTarget, center: Q) !Q {
    if (step.num <= 0) return error.InvalidStep;
    var frac = Q.zero;
    for (targets, 0..) |v, i| {
        for (targets[0..i]) |u| if (u.p == v.p) return error.DuplicatePrime;
        frac = try frac.add(try principalPart(try v.value.div(step), v.p));
    }
    const offset = try (try center.div(step)).sub(frac);
    const nearest = try (try offset.roundBinary(0)).toRational();
    return step.mul(try nearest.add(frac));
}

test "power basis trace, norm, division, determinant and embedding sum" {
    const K = NumberField(&.{ -2, 0, 0 });
    const a = K.generator;
    try std.testing.expect((try alg.Ops(K).pow(a, 3)).eql(K.int(2)));
    const x = try a.add(K.one);
    try std.testing.expectEqual(Q.int(3), try x.trace());
    try std.testing.expectEqual(Q.int(3), try x.norm());
    try std.testing.expectEqual(K.one, try (try K.one.div(x)).mul(x));
    try std.testing.expectEqual(Q.int(-108), try K.Order.power.discriminant());
    const u = math.cbrt(@as(f64, 2));
    const r = try K.embeddings(.{ .init(u, 0), .init(-u / 2, u * @sqrt(@as(f64, 3)) / 2), .init(-u / 2, -u * @sqrt(@as(f64, 3)) / 2) }, 1e-12);
    var s = R.zero;
    for (try r.images(x)) |z| s = s.add(z);
    try std.testing.expectApproxEqAbs((try x.trace()).toFloat(), s.re, 1e-13);
    try std.testing.expectError(error.DuplicateRoot, K.embeddings(@splat(.init(1, 0)), 1e-10));
    const B = NumberField(&.{ -1, 0 });
    try std.testing.expectError(error.DivisionByZero, B.one.div(try B.generator.add(B.one)));
}
test "joint denominator ideal, algebraic integers beyond power basis and (16.4)" {
    const K = NumberField(&.{ -5, 0 });
    const phi = try (try K.one.add(K.generator)).scale(try Q.init(1, 2));
    const order: K.Order = .{ .basis = .{ K.one, phi } };
    try order.validate();
    try std.testing.expectEqual(Q.int(5), try order.discriminant());
    try std.testing.expect(!try K.Order.power.contains(phi));
    const roots = try K.embeddings(.{ .init(@sqrt(@as(f64, 5)), 0), .init(-@sqrt(@as(f64, 5)), 0) }, 1e-12);
    const y = try K.one.div(K.generator);
    const xs = [_]K{ phi, y, try phi.mul(y), y };
    const l = try order.denominator(&xs);
    try std.testing.expectApproxEqAbs(@log2(@as(f64, 5)), l.log_index, 1e-13);
    for (l.basis) |b| for (xs) |x| try std.testing.expect(try order.contains(try b.mul(x)));
    try std.testing.expectApproxEqAbs(@log2((1 + @sqrt(@as(f64, 5))) / 2) + 0.5 * @log2(@as(f64, 5)), try order.size(roots, &xs), 1e-12);
    try std.testing.expectApproxEqAbs(@log2(@as(f64, 12)), try sizeQ(&.{ try Q.init(1, 4), try Q.init(1, 6), try Q.init(1, 4) }), 1e-13);
}
test "local lifting including 2 and nonintegral finite targets" {
    const targets = [_]LocalTarget{ .{ .p = 2, .value = try Q.init(-47, 24) }, .{ .p = 5, .value = try Q.init(7, 25) } };
    const step = Q.int(12);
    const center = try Q.init(-3, 2);
    const z = try lift(step, &targets, center);
    for (targets) |v| try std.testing.expect((try valuation(try (try z.sub(v.value)).div(step), v.p) orelse 0) >= 0);
    for ([_]u32{ 3, 7, 11 }) |p| try std.testing.expect((try valuation(try z.div(step), p) orelse 0) >= 0);
    try std.testing.expect(@abs(z.toFloat() - center.toFloat()) <= 6);
    try std.testing.expectError(error.NotPrime, valuation(z, 21));
    try std.testing.expectEqual(-math.inf(f64), try logAbsP(Q.zero, 2));
}
