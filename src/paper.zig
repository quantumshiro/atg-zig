//! Index to the December 9, 2026 preprint. The same number may denote
//! a theorem and an equation. Look them up in separate namespaces.
const std = @import("std");

pub const Result = struct {
    id: []const u8,
    kind: []const u8,
    page: u8,
    topic: []const u8,
    zig: []const u8,
    /// A related formal result, possibly with different hypotheses.
    lean: ?[]const u8,
    scope: []const u8,
};

pub const Display = struct {
    id: []const u8,
    page: u8,
    zig: []const u8,
};

fn statement(id: []const u8, kind: []const u8, page: u8, topic: []const u8, zig: []const u8, lean: ?[]const u8, scope: []const u8) Result {
    return .{ .id = id, .kind = kind, .page = page, .topic = topic, .zig = zig, .lean = lean, .scope = scope };
}

fn display(id: []const u8, page: u8, zig: []const u8) Display {
    return .{ .id = id, .page = page, .zig = zig };
}

// Edit the rows here, then run python3 tools/check_coverage.py --write.
pub const results = [_]Result{
    statement("1.1", "Theorem", 2, "Planar prices and stability", "bounds.Budget.traceBound", "Accuracy.stability", "Evaluates (1.1). Lean proves the two-error inequality for any shared product in positive finite dimension and supplies the spatial price systems through High.basics."),
    statement("1.2", "Corollary", 3, "Lower bound per copy", "bounds.PerCopy.compute", "WireSums.lower_bound", "Computes the finite losses. Lean derives both liminf bounds from the tensor decompositions, convergence and restriction hypotheses, including the maximum over a subexponential menu."),
    statement("2.1", "Theorem", 6, "Rank with two errors", "rank_proof.inspect", "BundleCut.robust", "Computes an exact rational witness. Lean derives the block layout and rank product from OpenAI’s shared labels for every cut, then proves the two-error bound with a floor of one."),
    statement("3.1", "Proposition", 8, "Spectral order and scalar extension", "spectral.Profile.validate", "Spectral.spectral", "Tests finite profiles. Lean proves compactness, strict comparison with one copy bound for every power and invariance under field extensions."),
    statement("3.2", "Lemma", 9, "Joint convexity", "metric.checkSegment", "SpatialLaws.joint", "Tests a finite segment. Lean proves joint convexity on arbitrary spectral spaces."),
    statement("3.3", "Proposition", 9, "Spectral geometry", "metric.quotient", "SpatialLaws.stability", "Forms a metric quotient. Lean proves stability under rescaling, completion and pointed ultralimits, with a complete geodesic extension."),
    statement("3.4", "Theorem", 9, "Squared midpoint inequality", "metric.comparison", "SpatialLaws.cat", "Checks the squared inequality on finite data. Lean proves CAT(0) comparison on geodesic spectral spaces."),
    statement("4.1", "Corollary", 9, "Readable labels and blocks", "copy.Label.extend", "ReadableBlocks.copy_law", "Constructs copies and optimizes block estimates. Lean proves OpenAI’s CopyLaw for all fields and placements, including arbitrary probability vectors supported on nonzero blocks."),
    statement("4.2", "Theorem", 10, "Flat diagonal law", "gaussian.spatialWidth", "Width.convex_diagonal_law", "Angular integration through dimension three. Lean covers convex Euclidean regions in every finite dimension."),
    statement("4.3", "Lemma", 11, "Three-point upper bound", "metric.diversity", "SpatialLaws.triangle", "Computes a finite diversity. Lean proves the perimeter bound for any triple in a spectral space."),
    statement("5.1", "Definition", 12, "Dyadic comparison", "modular.Witness.checkWide", "DirectCopies.belowMod_iff", "Checks one power with both errors. Lean proves equivalence to OpenAI’s comparison for dyadic supplies and rational targets."),
    statement("5.2", "Lemma", 12, "Semiring preorder", "restriction.Maps", "Flatten.comparison", "Composes local restrictions. Lean proves the modular semiring laws and rank monotonicity across every bipartition."),
    statement("5.3", "Lemma", 13, "Modular spectral comparison", "comparison.Family.check", "ModularLaws.paper_spectral", "Checks finite combinations. Lean proves equivalence with simultaneous modular spectral inequalities for a dyadic supply."),
    statement("5.4", "Lemma", 14, "Even radices", "restriction.EvenWitness.check", "EvenRadix.RadixCompare.dyadic", "Checks individual witnesses. Lean converts comparisons for every even radix to dyadic comparisons."),
    statement("5.5", "Lemma", 14, "Insertion on a segment", "metric.checkSegment", "SpatialLaws.insertion", "Checks the distance conditions. Lean inserts a site at any parameter on a segment while preserving all existing tensor evaluations."),
    statement("5.6", "Lemma", 15, "Filling a cube", "cube.Box.distanceSquared", "Solid.cube", "Checks exact squared corner distances and computes interpolants. Lean proves isometry of the entire solid cube in any CAT(0) space."),
    statement("5.7", "Proposition", 15, "Extension of modular spaces", "cube.Box.violation", "CubeGap.exclusion", "Finds a pair violating an ordinary-distance tolerance on a finite table. Lean proves complete extension, the modular line and a uniform gap under the missing-flat hypothesis."),
    statement("5.8", "Theorem", 16, "Euclidean modular flats", "hilbert.realize", "Flats.euclidean_flat", "Reconstructs finite rational squared-distance tables. General existence uses OpenAI’s comparison."),
    statement("5.9", "Corollary", 16, "Invariant Hilbert-space functionals", "hilbert.congruent", "Flats.isometry_invariant", "Proves equal prices for all congruent finite placements in OpenAI’s model, across ambient dimensions."),
    statement("5.10", "Lemma", 17, "Wire templates", "template.search.solve", "WireTemplates.bundles", "Solves for dyadic coefficients on supplied signed restrictions. Lean proves existence at all large widths under the spectral condition with one constant for both precision windows."),
    statement("5.11", "Corollary", 17, "Products of templates", "template.batch.truncate", "TemplateProduct.Batch.product", "Accumulates reachable width pairs with sparse multiprecision coefficients. Lean proves both tail estimates, including the ceiling in the high exponent."),
    statement("6.1", "Theorem", 18, "High-precision lower bound", "high.plan", "HighBound.bound", "Builds finite binary profiles with an exact denominator selector. Lean proves the finite threshold, both asymptotic bounds and the sublinear penalty case."),
    statement("6.2", "Lemma", 19, "Subsequence comparison", "lift.Schedule.budget", "Lifting.lifting", "Builds integral test rows and computes precision and selector budgets. Lean proves both subsequence results and OpenAI’s non-strict Lifting interface for all normalized prices."),
    statement("7.1", "Lemma", 23, "Boundary flux", "flux.optimize", "FluxBound.flux", "Finds the optimal determining sets. Lean proves the general boundary bound in both error modes, including uniform thresholds for variable walls and leg sets."),
    statement("8.1", "Theorem", 27, "Modular approximation", "bounds.Budget.geometric", "Accuracy.result", "Evaluates the loss. Lean proves the sharp bound, geometric minimization, parity and trace consequences for both modes in all positive finite dimensions."),
    statement("8.2", "Lemma", 27, "Tests by auxiliary wires", "spectral.Profile.probe", "Calculus.basics", "Constructs finite probes. Lean proves that a single auxiliary wire product works for a finite list of tensors in every positive Euclidean dimension."),
    statement("8.3", "Theorem", 31, "Correlation", "bounds.correlationLower", "Accuracy.agreement", "Computes the correlation lower bound. Lean proves the inequality and the equality cases for every nonempty subalphabet."),
    statement("8.4", "Corollary", 32, "One averaged functional", "symmetry.average", "Accuracy.agreement", "Averages supplied actions. Lean constructs one probability measure whose average passes every correlation test and is additive on nonzero products."),
    statement("8.5", "Corollary", 33, "Opposite terminals", "bounds.oppositeLower", "Coordinate.coordinate", "Evaluates the bound. Lean proves the logarithmic loss for arbitrary opposite unit vectors and a uniform square-root threshold when B ≤ n²."),
    statement("9.1", "Theorem", 35, "Conditional acceleration", "accelerator.conditional", "CertifiedSpeed.Certified.split", "Finds finite replacements. Lean proves the OpenAI worker version with a common denominator, price savings and both errors at 1000E. Its scale and input interface differ from the paper’s."),
    statement("9.2", "Lemma", 37, "Substitution at fixed precision", "substitution.wide.evaluate", "SubstitutionSum.substitution", "Contracts signed programs with weighted template rows. Lean proves both error estimates for arbitrary finite path sums and a linear exponent bound for template expansions."),
    statement("10.1", "Lemma", 39, "Precision compression", "task_sum.verify", "TaskContract.verify", "Checks a supplied sum of graph blocks, traffic, surviving paths and whole-entry substitutions. Lean proves signed expansion, error composition and the path bound under the local and size hypotheses."),
    statement("10.2", "Lemma", 50, "Sparse compaction", "compaction.Graph.solve", "SparseMatching.compaction", "Builds and certifies fixed graphs offline. Lean proves bounded degrees and simultaneous matching for all allowed active sets. The greedy scan and reserve queue have linear cost for a fixed input ratio."),
    statement("10.3", "Lemma", 50, "Lifting a sorter", "columnsort.Plan.run", "ColumnStable.lifting", "Lifts any short device by four fixed passes. Lean proves stability with sentinel padding, the polynomial position bound and bounded depth for fixed powers."),
    statement("11.1", "Lemma", 51, "One compression step", "island_ram.Program.compile", "IslandRam.complete", "Compiles graph blocks to a common tagged RAM and verifies the exact signed sum and support. Lean proves this finite identity, the stopping bounds and, with the packed word-program and traffic hypotheses, the asymptotic circuit size."),
    statement("12.1", "Theorem", 55, "Probe-induced distance changes", "potential.probes.Experiment.measure", "ProbeTheorem.distance_changes", "Proves the positive lower limit under exclusion of the next flat. ProbeAlgorithm covers the constructed layout, greedy packing and control work. ProbeReplay relates the exact grid arithmetic to the real margin."),
    statement("13.1", "Lemma", 57, "Tagged routing layer", "routing.Route.init", "TagRouteDecompose.Display.split", "Under exclusion of the next flat, Lean constructs uniform permutation controllers. It proves the signed expansion and truncation bounds for locally certified cuts and constructs a Section 14 layer from the resulting integral products."),
    statement("14.1", "Lemma", 65, "Descent to smaller stages", "descent.machine.execute", "StageDescentMachine.descent", "Checks stage contractions, assignments, delays and integer scale bounds on supplied transitions. Lean proves uniform precision and price saving, the common denominator and the iterated size estimate given the per-stage constructions."),
    statement("16.1", "Definition", 76, "Polynomial certificate", "polynomial.CutCertificate", "S16Certificate.Certificate", "Lean specifies the general polynomial certificate. Zig verifies polynomial cut rank on a finite grid. S16Minors.universal proves that this suffices for all complex assignments."),
    statement("16.2", "Lemma", 77, "Modular obstruction", "radix.Recovery.init", "S16Modular.obstruction", "Rounds whole products and recovers Gaussian Laurent coefficients with tail bounds. Lean proves the modular obstruction along unbounded parameter sequences with one threshold for all sufficiently large powers."),
    statement("16.3", "Lemma", 78, "Covering", "transfer.local.Problem", "S16Covering.covering", "Lean proves the exact weighted covering threshold at all places of any number field. Zig searches the trace-dual coefficient box with rational root enclosures and explicit resource limits."),
    statement("16.4", "Theorem", 79, "Archimedean transfer", "transfer.ArchTransfer", "S16ArchSpecialize.plane", "Encloses the selected trace and residual. Lean proves the archimedean obstruction for varying bundles, fields and selected places under the growth and certificate hypotheses."),
    statement("16.5", "Theorem", 81, "Transfer on a flattening", "bounds.rankLower", "S16ArchSpecialize.cut", "Computes finite rank estimates. Lean proves the archimedean transfer theorem for cuts using the flattening bound."),
    statement("16.6", "Lemma", 82, "Positive-measure interpolation", "transfer.samples.Grid", "S16Interpolation.interpolation", "Selects hierarchical samples from finite candidates and verifies all coefficient rows. Lean proves existence with a uniform bound on any positive-measure subset of the polydisc."),
    statement("16.7", "Theorem", 82, "Transfer at a finite prime", "transfer.PrimeTransfer", "S16Theorem.plane", "Computes local corrections, recovers coefficients on a monic chart and checks the resulting trace. Lean proves finite-prime transfer in the original polynomial coordinates."),
    statement("16.8", "Corollary", 85, "Finite-place flattening", "rank_proof.inspect", "S16Theorem.cut", "Checks rank and trace data. Lean proves transfer on a varying cut in the original polynomial coordinates."),
    statement("16.9", "Corollary", 85, "Transfer on a line", "transfer.selectedPower", "S16Theorem.line", "Evaluates selected embeddings. Lean derives the line from two sites and proves transfer at archimedean and finite places."),
    statement("17.1", "Lemma", 87, "Two-phase circuit bound", "circuit.inspectComplete", "RouteComplexity.both", "Checks finite circuits and dyadic size certificates. Lean derives the large-scale bound for both circuit families from the original matrices under the size, rank, spacing, factor, norm and scarcity hypotheses, including degree, height and inverse gap."),
    statement("A.1", "Theorem", 92, "Gaussian cut formula", "code.Code.bounds", "AppAbelian.gaussian_cut_formula", "Builds the cut partition and identity minor, and encloses the integral numerically. Lean proves the exact integral for finite abelian codes and their cosets on a Euclidean flat over any field."),
    statement("A.2", "Lemma", 93, "Segment extrusion", "code.Code.extrudedBounds", "AppAbelian.segment_extrusion", "Computes interval bounds for a segment. Lean proves both inequalities over any field, including positive characteristic."),
    statement("A.3", "Corollary", 94, "Zonotope extrusion", "code.Code.extrudedBounds", "AppAbelian.zonotope_extrusion", "Computes a sum of segment widths. Lean proves the price formula for arbitrary repeated placements with the stated support function."),
    statement("A.4", "Lemma", 94, "Successive digits", "code.Digits.verify", "AppOrdinal.index_digits", "Verifies an entire radix table. Lean proves the packed coset indexing, exact radix ratios, independence and prefix decoding in every reading order."),
    statement("A.5", "Proposition", 94, "Projection order", "gaussian.codeBounds", "AppAbelian.projection_order_formula", "Computes deterministic enclosures for the greedy integral. Lean proves equality with the spectral price, including projection ties."),
    statement("B.1", "Theorem", 97, "Scored exterior powers", "exterior.finiteMaximum", "AppScoredRates.scored_exterior", "Computes finite maxima and estimates the integral. Lean proves the expectation formula and finite logarithmic gap over every field, with corollaries for minors, shears and binary scores."),
    statement("B.2", "Lemma", 98, "Finite-length error", "exterior.finiteGap", "AppBlockLimit.finite_length", "Evaluates the finite gap. Lean proves convergence, attainment and the logarithmic finite-length error for nonzero one-color tables, including signed determinant sectors."),
    statement("B.3", "Lemma", 99, "Spans and common inputs", "exterior.substitute", "AppSubmodular.submodular", "Computes signed minors and spanning substitutions. Lean proves invariance, the grouped coefficient, the direct sum and triangular formulas and submodularity under the spanning hypothesis."),
    statement("B.4", "Lemma", 100, "Common segments", "exterior.support.Placement", "AppScoredMinkowski.compact_common", "Evaluates support functions and the scored line integral. Lean proves additivity for a common nonempty compact summand and identifies the compact cost with the expected optimum for spanning families."),
    statement("B.5", "Lemma", 100, "Scalar formula", "exterior.Bases.scoredLine", "AppScoredMinkowski.compact_scalar", "Computes the rank-one formula in natural logarithms. Lean proves the compact scalar formula, finite convex-hull correspondence and one-dimensional upper-envelope algorithm."),
    statement("B.6", "Proposition", 102, "Lifting the scalar formula", "exterior.Bases.scored", "AppScoredPrice.lift_basis", "Estimates higher-dimensional integrals. Lean lifts the scalar identity to maximizing bases, proves the greedy criterion and bounds the truncation and sampling errors for ideal independent draws."),
};

pub const equations = [_]Display{
    display("1.1", 3, "bounds.audit"),
    display("3.1", 8, "geometry.Plane.transport"),
    display("3.2", 9, "bounds.sumUpper"),
    display("4.1", 9, "copy.Label.extend"),
    display("4.2", 9, "bounds.blocksLower"),
    display("4.3", 10, "gaussian.spatialWidth"),
    display("6.1", 18, "bounds.heightPenalty"),
    display("8.1", 33, "bounds.Budget.lower"),
    display("9.1", 36, "program.evaluateWide"),
    display("10.1", 40, "energy.six.evaluate"),
    display("10.2", 41, "histogram.Histogram.energyBound"),
    display("10.3", 42, "shrink_reports.Step.compile"),
    display("10.4", 43, "dose.inspect"),
    display("10.5", 44, "halving.Moments.check"),
    display("10.6", 44, "lanes.bias.Advice.init"),
    display("10.7", 46, "repack.compile"),
    display("10.8", 47, "rounds.communication"),
    display("11.1", 51, "tag_cpu.Shape.hardware"),
    display("11.2", 51, "task_packets.Program.compile"),
    display("11.3", 53, "islands.accounting.measure"),
    display("12.1", 55, "potential.probes.Experiment.measure"),
    display("13.1", 57, "stage.Stage.evaluate"),
    display("13.2", 61, "potential.chains"),
    display("15.1", 70, "controller.capture.observe"),
    display("15.2", 72, "controller.execution.self"),
    display("16.1", 75, "shared.Target.prices"),
    display("16.2", 76, "bounds.directSum"),
    display("16.3", 77, "radix.Products"),
    display("16.4", 78, "number_field.NumberField"),
    display("16.5", 79, "transfer.Limits.init"),
    display("16.6", 80, "transfer.correctedPower"),
    display("16.7", 80, "transfer.ArchTransfer"),
    display("16.8", 82, "transfer.Chart"),
    display("16.9", 82, "transfer.samples.Grid"),
    display("16.10", 83, "transfer.PrimeTransfer"),
    display("16.11", 83, "transfer.Chart"),
    display("16.12", 83, "number_field.NumberField"),
    display("17.1", 86, "circuit.audit"),
    display("17.2", 86, "routes.Plan.evaluate"),
    display("17.3", 87, "circuit.scale.inspect"),
    display("17.4", 87, "circuit.scale.inspect"),
    display("17.5", 88, "routes.Plan.evaluate"),
    display("17.6", 89, "routes.Plan.evaluate"),
    display("17.7", 90, "degeneration.Split.choose"),
    display("17.8", 90, "degeneration.Split.encode"),
    display("17.9", 90, "circuit.checkFollower"),
    display("A.1", 92, "code.Code.spatialValue"),
    display("A.2", 93, "code.Code.extrudedValue"),
    display("A.3", 93, "code.Code.extrudedValue"),
    display("A.4", 94, "code.Code.digits"),
    display("A.5", 95, "gaussian.projectionChambers"),
    display("A.6", 96, "code.Code.projectionSize"),
    display("A.7", 96, "code.Code.cutRank"),
    display("B.1", 97, "exterior.finiteMaximum"),
    display("B.2", 97, "exterior.finiteGap"),
    display("B.3", 99, "exterior.substitute"),
    display("B.4", 100, "exterior.rankOnePair"),
};

pub fn result(id: []const u8) ?Result {
    for (results) |item| if (std.mem.eql(u8, item.id, id)) return item;
    return null;
}

pub fn equation(id: []const u8) ?Display {
    for (equations) |item| if (std.mem.eql(u8, item.id, id)) return item;
    return null;
}

fn Resolve(comptime owner: type, comptime path: []const u8) type {
    if (std.mem.indexOfScalar(u8, path, '.')) |i| return Resolve(@field(owner, path[0..i]), path[i + 1 ..]);
    return struct {
        const value = @field(owner, path);
    };
}

fn ResultApi(comptime id: []const u8) type {
    @setEvalBranchQuota(20000);
    const entry = result(id) orelse @compileError("Unknown paper statement " ++ id);
    return Resolve(@import("root.zig"), entry.zig);
}

fn EquationApi(comptime id: []const u8) type {
    @setEvalBranchQuota(20000);
    const entry = equation(id) orelse @compileError("Unknown paper equation " ++ id);
    return Resolve(@import("root.zig"), entry.zig);
}

/// Return the public function or type associated with a numbered statement.
/// Read result(id).?.scope for the precise relationship to the paper.
pub fn api(comptime id: []const u8) @TypeOf(ResultApi(id).value) {
    return ResultApi(id).value;
}

/// Return the primary public symbol for a numbered display.
pub fn equationApi(comptime id: []const u8) @TypeOf(EquationApi(id).value) {
    return EquationApi(id).value;
}

test "every numbered statement and display resolves through the public API" {
    @setEvalBranchQuota(400000);
    inline for (results) |item| _ = api(item.id);
    inline for (equations) |item| _ = equationApi(item.id);
    try std.testing.expect(result("15.1") == null);
    try std.testing.expectEqualStrings("controller.capture.observe", equation("15.1").?.zig);
    try std.testing.expectEqualStrings("Definition", result("5.1").?.kind);
    try std.testing.expect(equation("5.1") == null);
}
