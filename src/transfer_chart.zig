//! Monic charts, denominator clearing and all-sheet recovery in §16.7–9.
//! Points are [b,a₁,…,aₙ], with b the distinguished root.
//! The input polynomial uses m original coordinates instead.
const std = @import("std");
const math = std.math;
const Allocator = std.mem.Allocator;
const alg = @import("algebra.zig");
const Q = alg.Rational;
const Tensor = @import("tensor.zig").Tensor;
const Family = @import("polynomial.zig").Family;
const Grid = @import("interpolation_grid.zig").Grid;

pub fn Chart(comptime K: type, comptime n: usize, comptime m: usize) type {
    const R = alg.Ops(K);
    const T = Tensor(K);
    const Input = Family(K, m);
    const F = Family(K, n + 1);
    const G = Grid(K, n + 1);
    return struct {
        const Self = @This();
        pub const Term = F.ScalarTerm;
        pub const Point = F.Point;
        pub const Exponent = F.Exponent;

        /// b^degree = rhs(a,b), with every b-degree on the right strictly smaller.
        degree: u31,
        rhs: []const Term,
        /// Coordinates xⱼ = numerator[j](a,b) / denominator(a).
        denominator: []const Term,
        numerator: [m][]const Term,

        fn validateTerms(terms: []const Term) !void {
            for (terms) |t| {
                for (t.exp) |e| if (e < 0) return error.NegativeDegree;
                _ = try R.check(t.value);
            }
        }

        pub fn validate(self: Self) !void {
            if (self.degree == 0) return error.InvalidDegree;
            try validateTerms(self.rhs);
            for (self.rhs) |t| if (t.exp[0] >= self.degree) return error.InvalidDegree;
            try validateTerms(self.denominator);
            for (self.denominator) |t| if (t.exp[0] != 0) return error.SheetDependentDenominator;
            for (self.numerator) |terms| try validateTerms(terms);
            // Include duplicate exponents in the zero-polynomial check.
            for (self.denominator) |t| {
                var sum = R.zero;
                for (self.denominator) |u| if (std.mem.eql(i32, &t.exp, &u.exp)) {
                    sum = try R.add(sum, u.value);
                };
                if (!R.eql(sum, R.zero)) return;
            }
            return error.ZeroDenominator;
        }

        fn evaluate(terms: []const Term, point: Point) !K {
            var sum = R.zero;
            for (terms) |term| sum = try R.add(sum, try R.mul(term.value, try F.monomial(term.exp, point)));
            return sum;
        }

        pub fn denominatorAt(self: Self, point: Point) !K {
            try self.validate();
            for (point) |x| _ = try R.check(x);
            if (!R.eql(try R.pow(point[0], self.degree), try evaluate(self.rhs, point))) return error.NotOnChart;
            const d = try evaluate(self.denominator, point);
            if (R.eql(d, R.zero)) return error.Pole;
            return d;
        }

        pub fn coordinates(self: Self, point: Point) !Input.Point {
            const d = try self.denominatorAt(point);
            var x: Input.Point = undefined;
            for (self.numerator, &x) |terms, *y| y.* = try R.div(try evaluate(terms, point), d);
            return x;
        }

        pub const Reduced = struct {
            /// N(a,b) = d(a)^(D*t) f(x(a,b))^⊗t modulo the monic equation.
            numerator: F,
            denominator_degree: usize,
            power: u32,

            pub fn deinit(self: *Reduced) void {
                self.numerator.deinit();
                self.* = undefined;
            }

            pub fn scaleAt(self: Reduced, chart: Self, point: Point) !K {
                return R.pow(try chart.denominatorAt(point), self.denominator_degree);
            }

            pub fn specialize(self: Reduced, a: Allocator, chart: Self, point: Point) !T {
                const scale = try self.scaleAt(chart, point);
                var value = try self.numerator.evaluate(a, point);
                errdefer value.deinit();
                for (value.data) |*v| v.* = try R.div(v.*, scale);
                return value;
            }

            /// Recompute the polynomial identity, including the exact
            /// denominator exponent. This is independent of sample choices.
            pub fn verify(self: Reduced, a: Allocator, chart: Self, input: Input) !bool {
                var expected = try chart.reduce(a, input, self.power);
                defer expected.deinit();
                return self.denominator_degree == expected.denominator_degree and sameFamily(self.numerator, expected.numerator);
            }
        };

        fn sameFamily(x: F, y: F) bool {
            if (!std.mem.eql(usize, x.dims, y.dims) or x.terms.items.len != y.terms.items.len) return false;
            for (x.terms.items) |term| if (!term.value.eql(y.coefficient(term.exp) orelse return false)) return false;
            return true;
        }

        fn product(self: Self, a: Allocator, x: F, y: F) !F {
            var p = try x.product(a, y);
            defer p.deinit();
            return p.reduce(a, 0, self.degree, self.rhs);
        }

        /// Multiply value in place by a scalar polynomial raised to e,
        /// reducing after each multiplication to control b-degree.
        fn multiplyPower(self: Self, a: Allocator, value: *F, terms: []const Term, e: usize) !void {
            if (e == 0) return;
            const units = try a.alloc(usize, value.dims.len);
            defer a.free(units);
            @memset(units, 1);
            var p = try F.init(a, units);
            defer p.deinit();
            for (terms) |term| try p.addValues(term.exp, &.{term.value});
            try self.multiplyByFamilyPower(a, value, &p, e);
        }

        fn multiplyByFamilyPower(self: Self, a: Allocator, value: *F, p: *F, e: usize) !void {
            var k = e;
            while (k != 0) {
                if (k & 1 == 1) {
                    const next = try self.product(a, value.*, p.*);
                    value.deinit();
                    value.* = next;
                }
                k >>= 1;
                if (k != 0) {
                    const square = try self.product(a, p.*, p.*);
                    p.deinit();
                    p.* = square;
                }
            }
        }

        fn total(exp: Input.Exponent) !usize {
            var d: usize = 0;
            for (exp) |e| {
                if (e < 0) return error.NegativeDegree;
                d = try math.add(usize, d, @intCast(e));
            }
            return d;
        }

        pub fn reduce(self: Self, a: Allocator, input: Input, power: u32) !Reduced {
            try self.validate();
            var d: usize = 0;
            for (input.terms.items) |term| d = @max(d, try total(term.exp));
            const denominator_degree = try math.mul(usize, d, power);
            const units = try a.alloc(usize, input.dims.len);
            defer a.free(units);
            @memset(units, 1);
            var result = try F.init(a, units);
            errdefer result.deinit();
            try result.addValues(@splat(0), &.{R.one});
            if (power != 0) {
                var p = try F.init(a, input.dims);
                defer p.deinit();
                for (input.terms.items) |term| {
                    var value = try F.init(a, input.dims);
                    defer value.deinit();
                    try value.addTerm(@splat(0), term.value);
                    for (term.exp, self.numerator) |e, numerator| try self.multiplyPower(a, &value, numerator, @intCast(e));
                    try self.multiplyPower(a, &value, self.denominator, d - try total(term.exp));
                    for (value.terms.items) |u| try p.addTerm(u.exp, u.value);
                }
                try self.multiplyByFamilyPower(a, &result, &p, power);
            }
            return .{ .numerator = result, .denominator_degree = denominator_degree, .power = power };
        }

        pub const Recovery = struct {
            grid: G,
            scales: []const K,
            power: u32,

            pub fn deinit(self: *Recovery) void {
                self.grid.allocator.free(self.scales);
                self.grid.deinit();
                self.* = undefined;
            }

            /// Weights on the *uncleared* tensor powers f(xᵢ)^⊗t.
            pub fn weights(self: Recovery, a: Allocator, exp: Exponent) ![]K {
                const row = try self.grid.weights(a, exp);
                errdefer a.free(row);
                for (row, self.scales) |*w, s| w.* = try R.mul(w.*, s);
                return row;
            }

            /// Test against every possible basis monomial, including
            /// coefficients which happen to be zero in the input.
            pub fn verifyRow(self: Recovery, a: Allocator, exp: Exponent, row: []const K) !bool {
                if (row.len != self.scales.len) return error.InvalidShape;
                const plain = try a.alloc(K, row.len);
                defer a.free(plain);
                for (plain, row, self.scales) |*v, w, s| v.* = try R.div(w, s);
                return self.grid.verifyRow(exp, plain);
            }

            /// Samples are unpowered and listed in grid.points order.
            pub fn recover(self: Recovery, a: Allocator, samples: []const T) !F {
                if (samples.len != self.scales.len) return error.InvalidShape;
                const powered = try a.alloc(T, samples.len);
                defer a.free(powered);
                var done: usize = 0;
                defer for (powered[0..done]) |*v| v.deinit();
                for (powered, samples, self.scales) |*v, sample, scale| {
                    if (!sample.sameShape(samples[0])) return error.InvalidShape;
                    v.* = try sample.power(a, self.power);
                    done += 1;
                    for (v.data) |*x| x.* = try R.mul(x.*, scale);
                }
                return self.grid.interpolate(a, powered);
            }

            pub fn verifySamples(self: Recovery, a: Allocator, reduced: Reduced, samples: []const T) !bool {
                if (self.power != reduced.power) return false;
                var actual = try self.recover(a, samples);
                defer actual.deinit();
                return sameFamily(actual, reduced.numerator);
            }
        };

        /// Select enough complete fibers for all reduced coefficients.
        /// Requiring degree distinct roots ensures that each selected
        /// fiber is separable, even if N does not use the top b powers.
        pub fn recovery(self: Self, a: Allocator, reduced: Reduced, candidates: []const Point) !Recovery {
            try self.validate();
            var degrees: G.Degrees = @splat(0);
            degrees[0] = self.degree - 1;
            for (reduced.numerator.terms.items) |term| {
                if (term.exp[0] >= self.degree) return error.InvalidDegree;
                for (&degrees, term.exp) |*d, e| {
                    if (e < 0) return error.NegativeDegree;
                    d.* = @max(d.*, @as(u31, @intCast(e)));
                }
            }
            for (candidates) |point| _ = try self.denominatorAt(point);
            var grid = try G.select(a, degrees, candidates);
            errdefer grid.deinit();
            const scales = try a.alloc(K, grid.points.len);
            errdefer a.free(scales);
            for (scales, grid.points) |*s, point| s.* = try reduced.scaleAt(self, point);
            return .{ .grid = grid, .scales = scales, .power = reduced.power };
        }
    };
}

test "monic chart powers and all-sheet recovery with a nonconstant denominator" {
    const a = std.testing.allocator;
    const H = Chart(Q, 1, 2);
    const chart = H{
        .degree = 2,
        .rhs = &.{.{ .exp = .{ 0, 1 }, .value = Q.one }},
        .denominator = &.{ .{ .exp = .{ 0, 1 }, .value = Q.one }, .{ .exp = .{ 0, 0 }, .value = Q.one } },
        .numerator = .{ &.{.{ .exp = .{ 1, 0 }, .value = Q.one }}, &.{.{ .exp = .{ 0, 1 }, .value = Q.one }} },
    };
    var f = try Family(Q, 2).init(a, &.{2});
    defer f.deinit();
    try f.addValues(.{ 2, 0 }, &.{ Q.one, Q.zero });
    try f.addValues(.{ 0, 1 }, &.{ Q.one, Q.zero });
    try f.addValues(.{ 0, 0 }, &.{ Q.one, Q.zero });
    try f.addValues(.{ 1, 1 }, &.{ Q.zero, Q.one });
    var reduced = try chart.reduce(a, f, 2);
    defer reduced.deinit();
    try std.testing.expect(try reduced.verify(a, chart, f));
    try std.testing.expectEqual(4, reduced.denominator_degree);
    // d² f = (1 + 4a + 2a², ab). Inspect the square before sampling.
    for ([_]i128{ 1, 8, 20, 16, 4 }, 0..) |value, j| {
        const row = reduced.numerator.coefficient(.{ 0, @intCast(j) }).?;
        try std.testing.expectEqualSlices(Q, &.{ Q.int(value), Q.zero, Q.zero, Q.int(@intFromBool(j == 3)) }, row.data);
    }
    for ([_]i128{ 1, 4, 2 }, 1..) |value, j| {
        const row = reduced.numerator.coefficient(.{ 1, @intCast(j) }).?;
        try std.testing.expectEqualSlices(Q, &.{ Q.zero, Q.int(value), Q.int(value), Q.zero }, row.data);
    }
    var candidates: [10]H.Point = undefined;
    for (0..5) |j| {
        const k: i128 = @intCast(j + 1);
        candidates[2 * j] = .{ Q.int(k), Q.int(k * k) };
        candidates[2 * j + 1] = .{ Q.int(-k), Q.int(k * k) };
    }
    try std.testing.expectError(error.NoGrid, chart.recovery(a, reduced, candidates[0..9]));
    candidates[0][0] = Q.int(-1);
    try std.testing.expectError(error.NoGrid, chart.recovery(a, reduced, &candidates));
    candidates[0][0] = Q.one;
    var plan = try chart.recovery(a, reduced, &candidates);
    defer plan.deinit();
    var samples: [10]Tensor(Q) = undefined;
    var done: usize = 0;
    defer for (samples[0..done]) |*v| v.deinit();
    for (&samples, plan.grid.points, 0..) |*v, point, i| {
        v.* = try f.evaluate(a, try chart.coordinates(point));
        done += 1;
        var direct = try v.power(a, 2);
        defer direct.deinit();
        var specialized = try reduced.specialize(a, chart, point);
        defer specialized.deinit();
        try std.testing.expect(specialized.eql(direct));
        const exp = try plan.grid.exponent(i);
        const row = try plan.weights(a, exp);
        defer a.free(row);
        try std.testing.expect(try plan.verifyRow(a, exp, row));
        row[0] = try row[0].add(Q.one);
        try std.testing.expect(!try plan.verifyRow(a, exp, row));
    }
    try std.testing.expect(try plan.verifySamples(a, reduced, &samples));
    samples[0].data[0] = Q.zero;
    try std.testing.expect(!try plan.verifySamples(a, reduced, &samples));
    reduced.denominator_degree -= 1;
    try std.testing.expect(!try reduced.verify(a, chart, f));
    try std.testing.expectError(error.NotOnChart, chart.coordinates(.{ Q.one, Q.zero }));
    var bad = chart;
    bad.denominator = &.{ .{ .exp = .{ 0, 1 }, .value = Q.one }, .{ .exp = .{ 0, 0 }, .value = Q.int(-1) } };
    try std.testing.expectError(error.Pole, bad.coordinates(.{ Q.one, Q.one }));
    bad.denominator = &.{ .{ .exp = .{ 0, 1 }, .value = Q.one }, .{ .exp = .{ 0, 1 }, .value = Q.int(-1) } };
    try std.testing.expectError(error.ZeroDenominator, bad.validate());
    bad.denominator = chart.numerator[0];
    try std.testing.expectError(error.SheetDependentDenominator, bad.validate());
    bad = chart;
    bad.degree = 1;
    bad.rhs = chart.numerator[0];
    try std.testing.expectError(error.InvalidDegree, bad.validate());
    try f.addValues(.{ 1, -1 }, &.{ Q.one, Q.one });
    try std.testing.expectError(error.NegativeDegree, chart.reduce(a, f, 2));
}

test "constant base, all Gaussian sheets, zeroth power and zero polynomial" {
    const a = std.testing.allocator;
    const K = @import("number_field.zig").NumberField(&.{ 1, 0 });
    const i = K.generator;
    const H = Chart(K, 0, 1);
    const chart = H{ .degree = 2, .rhs = &.{.{ .exp = .{0}, .value = K.int(-1) }}, .denominator = &.{.{ .exp = .{0}, .value = K.one }}, .numerator = .{&.{.{ .exp = .{1}, .value = K.one }}} };
    const points = [_]H.Point{ .{i}, .{try i.neg()} };
    var f = try Family(K, 1).init(a, &.{});
    defer f.deinit();
    var zero = try chart.reduce(a, f, 3);
    defer zero.deinit();
    try std.testing.expectEqual(0, zero.numerator.terms.items.len);
    var unit = try chart.reduce(a, f, 0);
    defer unit.deinit();
    try std.testing.expectEqual(K.one, unit.numerator.coefficient(.{0}).?.data[0]);
    try f.addValues(.{1}, &.{K.one});
    var reduced = try chart.reduce(a, f, 3);
    defer reduced.deinit();
    try std.testing.expectEqual(K.int(-1), reduced.numerator.coefficient(.{1}).?.data[0]);
    var plan = try chart.recovery(a, reduced, &points);
    defer plan.deinit();
    var p = try f.evaluate(a, try chart.coordinates(points[0]));
    defer p.deinit();
    var q = try f.evaluate(a, try chart.coordinates(points[1]));
    defer q.deinit();
    try std.testing.expect(try plan.verifySamples(a, reduced, &.{ p, q }));
}

fn chartAllocation(a: Allocator) !void {
    const chart = Chart(Q, 0, 1){ .degree = 1, .rhs = &.{.{ .exp = .{0}, .value = Q.int(7) }}, .denominator = &.{.{ .exp = .{0}, .value = Q.int(2) }}, .numerator = .{&.{.{ .exp = .{1}, .value = Q.one }}} };
    var f = try Family(Q, 1).init(a, &.{});
    defer f.deinit();
    try f.addValues(.{1}, &.{Q.one});
    var reduced = try chart.reduce(a, f, 2);
    defer reduced.deinit();
    const point = .{Q.int(7)};
    var plan = try chart.recovery(a, reduced, &.{point});
    defer plan.deinit();
    var v = try f.evaluate(a, try chart.coordinates(point));
    defer v.deinit();
    try std.testing.expect(try plan.verifySamples(a, reduced, &.{v}));
}

test "monic chart and recovery release intermediate polynomials on failure" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, chartAllocation, .{});
}
