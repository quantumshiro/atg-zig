//! Emit closed Lean obligations from this build of the library.
const std = @import("std");
const atg = @import("atg");
const Writer = std.Io.Writer;
const Allocator = std.mem.Allocator;

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    var buffer: [8192]u8 = undefined;
    var stream = std.Io.File.Writer.init(.stdout(), init.io, &buffer);
    const w = &stream.interface;
    try w.writeAll(
        \\import AtgCheck
        \\open AtgCheck OAI.NumberTheory.Transcendence
        \\open scoped Classical
        \\set_option maxHeartbeats 4000000
        \\set_option maxRecDepth 4000
        \\
    );
    try shared(a, w);
    try widths(a, w);
    try congruence(a, w);
    try solid(w);
    try wireWindow(a, w);
    try routeCertificate(a, w);
    try comparison(a, w);
    try repetition(a, w);
    try liftCertificate(a, w);
    try highProfile(a, w);
    try motionCertificate(a, w);
    try fluxCertificate(a, w);
    try tileCertificate(a, w);
    try substitutionCertificate(a, w);
    try portCertificate(a, w);
    try @import("poincare_cases.zig").emit(w);
    try @import("lanes_cases.zig").emit(a, w);
    try @import("repack_cases.zig").emit(a, w);
    try @import("lift_cases.zig").emit(a, w);
    try @import("chain_cases.zig").emit(a, w);
    try @import("pipeline_cases.zig").emit(a, w);
    try @import("report_cases.zig").emit(a, w);
    try @import("load_cases.zig").emit(a, w);
    try @import("probe_cases.zig").emit(a, w);
    try @import("shrink_cases.zig").emit(a, w);
    try @import("motif_cases.zig").emit(a, w);
    try @import("fusion_cases.zig").emit(a, w);
    try @import("halving_cases.zig").emit(a, w);
    try @import("rounds_cases.zig").emit(a, w);
    try @import("planes_cases.zig").emit(a, w);
    try @import("task_tree_cases.zig").emit(a, w);
    try @import("task_truth_cases.zig").emit(a, w);
    try @import("source_cases.zig").emit(a, w);
    try @import("tasks_cases.zig").emit(a, w);
    try @import("task_sum_cases.zig").emit(a, w);
    try @import("tag_ram_cases.zig").emit(a, w);
    try @import("delayed_cases.zig").emit(a, w);
    try @import("packets_cases.zig").emit(a, w);
    try @import("islands_cases.zig").emit(a, w);
    try @import("island_ram_cases.zig").emit(a, w);
    try @import("zig_cases.zig").emit(a, w);
    try sortedCertificate(a, w);
    try compactCertificate(a, w);
    try shrinkCertificate(a, w);
    try divisibility(w);
    try trim(w);
    try exactArithmetic(a, w);
    try traceLifts(a, w);
    try replay(a, w);
    try compression(a, w);
    try checkedController(a, w);
    try wideRails(a, w);
    try minor(a, w);
    try powers(a, w);
    try routing(a, w);
    try @import("appendix_cases.zig").emit(a, w);
    try @import("transfer_cases.zig").emit(a, w);
    try @import("circuit_cases.zig").emit(a, w);
    try w.writeAll("#print axioms AtgCheck.Abelian.segment\n#print axioms AtgCheck.Transfer.Products.shorten\n#print axioms AtgCheck.Transfer.Products.modular\n#print axioms AtgCheck.Transfer.Products.contradiction\n#print axioms AtgCheck.Circuit.Scheme.certificate\n#print axioms AtgCheck.Laurent.ordered\n#print axioms AtgCheck.Laurent.Bound.log_sum\n#print axioms AtgCheck.Route.gap\n#print axioms AtgCheck.Route.gap_B\n#print axioms AtgCheck.Route.rank_bits\n#print axioms AtgCheck.Route.slab_sum\n#print axioms AtgCheck.Abelian.segment_extrusion\n#print axioms AtgCheck.Abelian.zonotope_extrusion\n#print axioms AtgCheck.Abelian.projection_order_formula\n#print axioms AtgCheck.Abelian.gaussian_cut_formula\n#print axioms AtgCheck.Abelian.geometric_limit\n#print axioms AtgCheck.Abelian.packed_number\n#print axioms AtgCheck.Abelian.prefix_decode\n#print axioms AtgCheck.Abelian.index_digits\n#print axioms AtgCheck.Abelian.submodular\n#print axioms AtgCheck.Abelian.body_width\n#print axioms AtgCheck.Abelian.symmetric_support\n#print axioms AtgCheck.Transfer.CutLaw.lower\n#print axioms AtgCheck.Transfer.PlaneLaw.lower\n#print axioms AtgCheck.Transfer.Framework.euclidean\n#print axioms AtgCheck.Transfer.Framework.cut\n#print axioms AtgCheck.Transfer.Framework.forbidden\n#print axioms AtgCheck.Route.Event.price\n#print axioms AtgCheck.Route.Event.Decode.output\n#print axioms AtgCheck.Route.Event.ordered_price\n#print axioms AtgCheck.Route.Labels.slice\n#print axioms AtgCheck.Route.Labels.price\n#print axioms AtgCheck.Route.Plan.two_phase\n#print axioms AtgCheck.Route.Plan.one_phase\n#print axioms AtgCheck.Poincare.strict\n#print axioms AtgCheck.Poincare.sparse\n#print axioms AtgCheck.Poincare.long_walk\n#print axioms AtgCheck.Poincare.replacement\n#print axioms AtgCheck.Poincare.fixed_degree\n#print axioms AtgCheck.Poincare.excluded\n#print axioms AtgCheck.Poincare.Encoding.verified\n#print axioms AtgCheck.Transfer.Growth.obstruction\n#print axioms AtgCheck.Transfer.Growth.modular\n#print axioms AtgCheck.Scored.finite_length\n#print axioms AtgCheck.Scored.converges\n#print axioms AtgCheck.Scored.attained\n#print axioms AtgCheck.Poincare.supply\n#print axioms AtgCheck.Poincare.reduction\n#print axioms AtgCheck.Poincare.select\n#print axioms AtgCheck.Shrink.refined\n#print axioms AtgCheck.Dose.decay\n#print axioms AtgCheck.Dose.block\n#print axioms AtgCheck.Dose.counted\n#print axioms AtgCheck.Dose.Uses.joined\n#print axioms AtgCheck.Dose.Local.joined\n#print axioms AtgCheck.Dose.tail\n#print axioms AtgCheck.Dose.rms\n#print axioms AtgCheck.Dose.peak\n#print axioms AtgCheck.Dose.base_mean\n#print axioms AtgCheck.Route.Pass.smooth\n#print axioms AtgCheck.Route.Event.Lift.assemble\n#print axioms AtgCheck.Route.Event.Lift.rank\n#print axioms AtgCheck.Route.Pass.works\n#print axioms AtgCheck.Scored.coefficient\n#print axioms AtgCheck.Scored.transvection\n#print axioms AtgCheck.Scored.add_spanned\n#print axioms AtgCheck.Scored.fiber_eq\n#print axioms AtgCheck.Bias.list\n#print axioms AtgCheck.Walsh.short\n#print axioms AtgCheck.Walsh.field_list\n#print axioms AtgCheck.Walsh.mix\n#print axioms AtgCheck.Walsh.group_sign\n#print axioms AtgCheck.Walsh.certified\n#print axioms AtgCheck.Scored.direct_sum\n#print axioms AtgCheck.Scored.frame\n#print axioms AtgCheck.Scored.lower_sector\n#print axioms AtgCheck.Scored.triangular\n#print axioms AtgCheck.Scored.submodular\n#print axioms AtgCheck.Scored.price_mono\n#print axioms AtgCheck.Scored.score_mono\n#print axioms AtgCheck.Scored.shift\n#print axioms AtgCheck.Scored.joint\n#print axioms AtgCheck.Scored.scale\n#print axioms AtgCheck.Scored.add_le\n#print axioms AtgCheck.Scored.bracket\n#print axioms AtgCheck.Transfer.Arch.finite\n#print axioms AtgCheck.Transfer.Growth.archimedean\n#print axioms AtgCheck.Transfer.Arch.plane\n#print axioms AtgCheck.Transfer.Arch.cut\n#print axioms AtgCheck.Transfer.LineLaw.exists_line\n#print axioms AtgCheck.Transfer.Arch.line\n#print axioms AtgCheck.Route.Bank.local_gate\n#print axioms AtgCheck.Route.Bank.Execution.ordered\n#print axioms AtgCheck.Route.Bank.Execution.smooth\n#print axioms AtgCheck.Repack.distinct\n#print axioms AtgCheck.Repack.pair\n#print axioms AtgCheck.Repack.variance\n#print axioms AtgCheck.Repack.block_bound\n#print axioms AtgCheck.Repack.simultaneous\n#print axioms AtgCheck.Repack.choice\n#print axioms AtgCheck.Repack.Grid.shape\n#print axioms AtgCheck.Repack.Grid.mean_good\n#print axioms AtgCheck.Scored.common_segment\n#print axioms AtgCheck.Scored.common_zonotope\n#print axioms AtgCheck.Scored.pair_price\n#print axioms AtgCheck.Route.enough\n#print axioms AtgCheck.Route.Bank.Script.calendar\n#print axioms AtgCheck.Route.Bank.Script.implements\n#print axioms AtgCheck.Route.Bank.Script.two_phase\n#print axioms AtgCheck.Route.Bank.Script.one_phase\n#print axioms AtgCheck.Repack.Network.unique\n#print axioms AtgCheck.Repack.Network.limit\n#print axioms AtgCheck.Repack.Network.terminates\n#print axioms AtgCheck.Repack.Network.bases\n#print axioms AtgCheck.Repack.Network.ratio\n#print axioms AtgCheck.Repack.balance\n#print axioms AtgCheck.Repack.translate\n#print axioms AtgCheck.Repack.shift\n#print axioms AtgCheck.Transfer.Prime.obstruction\n#print axioms AtgCheck.Transfer.Chart.transfer\n#print axioms AtgCheck.Transfer.Chart.plane\n#print axioms AtgCheck.Transfer.Chart.cut\n#print axioms AtgCheck.Transfer.Chart.line\n#print axioms AtgCheck.Scored.pair_formula\n#print axioms AtgCheck.Scored.has_logistic\n#print axioms AtgCheck.Scored.Logistic.invariant\n#print axioms AtgCheck.Scored.unique_law\n#print axioms AtgCheck.Scored.scalar_formula\n#print axioms AtgCheck.Route.Space.Presentation.two_phase\n#print axioms AtgCheck.Route.Space.Presentation.one_phase\n#print axioms AtgCheck.Route.Series.both\n#print axioms AtgCheck.Route.Series.alone\n#print axioms AtgCheck.Repack.Pad.back\n#print axioms AtgCheck.Repack.Pad.valid_join\n#print axioms AtgCheck.Repack.Pad.contraction\n#print axioms AtgCheck.Repack.positions\n#print axioms AtgCheck.Repack.mass_bound\n#print axioms AtgCheck.Repack.peak\n#print axioms AtgCheck.Repack.maximum_mean\n#print axioms AtgCheck.Transfer.Chart.MonicChart.transfer\n#print axioms AtgCheck.Transfer.Chart.MonicChart.plane\n#print axioms AtgCheck.Transfer.Chart.MonicChart.cut\n#print axioms AtgCheck.Transfer.Chart.MonicChart.line\n#print axioms AtgCheck.Route.Labels.on\n#print axioms AtgCheck.Route.Space.Sizes.width\n#print axioms AtgCheck.Route.Space.Sizes.framework\n#print axioms AtgCheck.Route.Plain.certificate\n#print axioms AtgCheck.Route.Space.Presentation.baseline\n#print axioms AtgCheck.Route.Space.Presentation.transfer\n#print axioms AtgCheck.Scored.Maximizes.high_count\n#print axioms AtgCheck.Scored.lift_basis\n#print axioms AtgCheck.Scored.flat_expectation\n#print axioms AtgCheck.Scored.scored_price\n#print axioms AtgCheck.Scored.flat_law\n#print axioms AtgCheck.Scored.scored_exterior\n#print axioms AtgCheck.Scored.sector_price\n#print axioms AtgCheck.Repack.Stripe.intersection\n#print axioms AtgCheck.Repack.Stripe.leaves\n#print axioms AtgCheck.Repack.Stripe.trees\n#print axioms AtgCheck.Repack.Stripe.regular\n#print axioms AtgCheck.Repack.Network.cut_length\n#print axioms AtgCheck.Repack.bar_tail\n#print axioms AtgCheck.Repack.estimates\n#print axioms AtgCheck.Repack.mixing\n#print axioms AtgCheck.Scored.compact_common\n#print axioms AtgCheck.Scored.compact_scalar\n#print axioms AtgCheck.Scored.compact_formula\n#print axioms AtgCheck.Scored.compact_lipschitz\n#print axioms AtgCheck.Scored.compact_hull\n#print axioms AtgCheck.Scored.laplace_sign\n#print axioms AtgCheck.Scored.laplace\n#print axioms AtgCheck.Scored.minor_sector_eq\n#print axioms AtgCheck.Scored.minor_restriction\n#print axioms AtgCheck.Scored.minor_recover\n#print axioms AtgCheck.Scored.minor_bounds\n#print axioms AtgCheck.Scored.minor_bound\n#print axioms AtgCheck.Scored.shear_basis\n#print axioms AtgCheck.Scored.shear_optimum\n#print axioms AtgCheck.Scored.shear_limit\n#print axioms AtgCheck.Scored.pair_gap\n#print axioms AtgCheck.Scored.bits_best\n#print axioms AtgCheck.Scored.binary_exterior\n#print axioms AtgCheck.Scored.Mixture.logistic_vector\n#print axioms AtgCheck.Scored.Mixture.vector_char\n#print axioms AtgCheck.Scored.Mixture.projection\n#print axioms AtgCheck.Scored.Mixture.converges\n#print axioms AtgCheck.Scored.Mixture.omitted_mean\n#print axioms AtgCheck.Scored.Mixture.product_limit\n#print axioms AtgCheck.Halving.calibrated\n#print axioms AtgCheck.Halving.Binary.schedule\n#print axioms AtgCheck.Halving.Binary.geometric\n#print axioms AtgCheck.Halving.Binary.structure_bound\n#print axioms AtgCheck.Halving.Binary.limit\n#print axioms AtgCheck.Halving.Binary.combined\n#print axioms AtgCheck.Halving.Binary.halve\n#print axioms AtgCheck.Halving.Parameters.square_cost\n#print axioms AtgCheck.Halving.Parameters.first\n#print axioms AtgCheck.Halving.Parameters.second\n#print axioms AtgCheck.Halving.initial\n#print axioms AtgCheck.Halving.Budget.normalize\n#print axioms AtgCheck.Halving.Budget.again\n#print axioms AtgCheck.Halving.Binary.cycle\n#print axioms AtgCheck.Halving.measured\n#print axioms AtgCheck.Halving.Record.accepted\n#print axioms AtgCheck.Halving.Trace.checked\n#print axioms AtgCheck.Scored.greedy_iff\n#print axioms AtgCheck.Scored.Mixture.tail_bias\n#print axioms AtgCheck.Scored.Mixture.scored_explicit\n#print axioms AtgCheck.Scored.Mixture.finite_approximation\n#print axioms AtgCheck.Scored.Mixture.confidence\n#print axioms AtgCheck.StageDescent.Window.local_error\n#print axioms AtgCheck.StageDescent.Change.split\n#print axioms AtgCheck.StageDescent.Layer.denominator\n#print axioms AtgCheck.StageDescent.Layer.local_close\n#print axioms AtgCheck.StageDescent.Frame.laws\n#print axioms AtgCheck.StageDescent.Splice.wired\n#print axioms AtgCheck.StageDescent.Splice.price\n#print axioms AtgCheck.Scored.transport_bound\n#print axioms AtgCheck.Scored.block_window\n#print axioms AtgCheck.Scored.Mixture.body_confidence\n#print axioms AtgCheck.StageDescent.Deal.stable\n#print axioms AtgCheck.StageDescent.Deal.Distribution.capacity\n#print axioms AtgCheck.StageDescent.Schedule.length\n#print axioms AtgCheck.StageDescent.volume.physical\n#print axioms AtgCheck.StageDescent.volume.paths\n#print axioms AtgCheck.StageDescent.volume.discarded\n#print axioms AtgCheck.StageDescent.Binary.depth\n#print axioms AtgCheck.StageDescent.Binary.rearrangeable\n#print axioms AtgCheck.StageDescent.Run.descent\n#print axioms AtgCheck.Halving.Scale.sufficient\n#print axioms AtgCheck.Halving.Scale.round_limit\n#print axioms AtgCheck.Halving.Scale.strict\n#print axioms AtgCheck.Halving.Scale.rate_limit\n#print axioms AtgCheck.Halving.Scale.remaining\n#print axioms AtgCheck.Halving.Scale.growth\n#print axioms AtgCheck.Halving.Scale.high_limit\n#print axioms AtgCheck.Halving.Scale.peak_limit\n#print axioms AtgCheck.Halving.Scale.cut_asymptotic\n#print axioms AtgCheck.Halving.Scale.graph_cut\n#print axioms AtgCheck.Halving.Scale.across\n#print axioms AtgCheck.Halving.Scale.traffic\n#print axioms AtgCheck.Halving.Scale.messages\n#print axioms AtgCheck.Halving.Scale.uniform_work\n#print axioms AtgCheck.Halving.Scale.negligible\n#print axioms AtgCheck.Halving.Scale.Sizes.bound\n#print axioms AtgCheck.Halving.Scale.dictionary\n#print axioms AtgCheck.Halving.Scale.exponent\n#print axioms AtgCheck.Halving.Scale.telescope\n#print axioms AtgCheck.Halving.Scale.contraction\n#print axioms AtgCheck.Halving.Scale.with_active\n#print axioms AtgCheck.Halving.Scale.grow_iff\n#print axioms AtgCheck.Halving.Scale.shrink_iff\n#print axioms AtgCheck.Halving.Scale.upper_power\n#print axioms AtgCheck.Scored.Envelope.scored_line\n#print axioms AtgCheck.Scored.Envelope.integral\n#print axioms AtgCheck.Scored.Envelope.hinge\n#print axioms AtgCheck.Probe.distance_changes\n#print axioms AtgCheck.Probe.activation_bound\n#print axioms AtgCheck.Probe.Layout.force\n#print axioms AtgCheck.StageDescent.Series.Config.descent\n#print axioms AtgCheck.StageDescent.Series.Config.accelerate\n#print axioms AtgCheck.StageDescent.Binary.One.shared\n#print axioms AtgCheck.Planes.read\n#print axioms AtgCheck.Planes.network\n#print axioms AtgCheck.Planes.grouped\n#print axioms AtgCheck.Planes.gap_digit\n#print axioms AtgCheck.Tasks.dictionary\n#print axioms AtgCheck.Tasks.reassemble\n#print axioms AtgCheck.Tasks.unambiguous\n#print axioms AtgCheck.Tasks.Trie.correct\n#print axioms AtgCheck.Feedback.coordinate\n#print axioms AtgCheck.Feedback.obstruction\n#print axioms AtgCheck.Feedback.Controller.cheap\n#print axioms AtgCheck.Feedback.Plan.compressed\n#print axioms AtgCheck.Feedback.RAM.unique\n#print axioms AtgCheck.Feedback.Execution.identity_sum\n#print axioms AtgCheck.Probe.Subdivision.Kit.activation\n#print axioms AtgCheck.Probe.Subdivision.Kit.bounded\n#print axioms AtgCheck.Probe.Masks.exists_advice\n#print axioms AtgCheck.Tasks.Ports.contraction\n#print axioms AtgCheck.Tasks.Ports.paths\n#print axioms AtgCheck.Tasks.Replicas.same_sum\n#print axioms AtgCheck.Tasks.Reports.exchange\n#print axioms AtgCheck.Probe.Subdivision.activated\n#print axioms AtgCheck.Probe.Subdivision.work\n#print axioms AtgCheck.Probe.Subdivision.run_eq\n#print axioms AtgCheck.Feedback.System.diagonal\n#print axioms AtgCheck.Feedback.System.impossible\n#print axioms AtgCheck.Feedback.Balance.joint\n#print axioms AtgCheck.Feedback.Balance.Relay.assign\n#print axioms AtgCheck.Zig.Size.correct\n#print axioms AtgCheck.Zig.Encode.correct\n#print axioms AtgCheck.Zig.Decode.correct\n#print axioms AtgCheck.Zig.inverse\n#print axioms AtgCheck.Zig.CheckSet.correct\n#print axioms AtgCheck.Zig.Sign.splice_correct\n#print axioms AtgCheck.Zig.Multinomial.correct\n#print axioms AtgCheck.Tasks.Relay.sound\n#print axioms AtgCheck.Tasks.Relay.contraction\n#print axioms AtgCheck.Repack.Grid.recover\n#print axioms AtgCheck.Repack.Grid.first\n#print axioms AtgCheck.Repack.Grid.Score.summary_correct\n#print axioms AtgCheck.Repack.Grid.Score.first_iff\n#print axioms AtgCheck.Probe.Exact.Setup.verified\n#print axioms AtgCheck.Feedback.RAM.tiled_unique\n#print axioms AtgCheck.Feedback.Budget.admits\n#print axioms AtgCheck.Feedback.Budget.allocate\n#print axioms AtgCheck.Feedback.Budget.traffic\n#print axioms AtgCheck.Feedback.Budget.memory\n#print axioms AtgCheck.Feedback.Loaded.exact\n#print axioms AtgCheck.Feedback.Premises.diagonal\n#print axioms AtgCheck.Feedback.Budget.impossible\n#print axioms AtgCheck.Feedback.Budget.next\n#print axioms AtgCheck.Histogram.Fits.sequence\n#print axioms AtgCheck.Histogram.compressed\n#print axioms AtgCheck.Histogram.literal\n#print axioms AtgCheck.Histogram.charge\n#print axioms AtgCheck.Shrink.placement\n#print axioms AtgCheck.Shrink.refine_all\n#print axioms AtgCheck.Tasks.Panel.verify\n#print axioms AtgCheck.Tasks.Panel.path_count\n#print axioms AtgCheck.Tasks.Panel.Term.flatten\n#print axioms AtgCheck.TagRoute.Settings.Good.normalized\n#print axioms AtgCheck.TagRoute.Settings.Good.length\n#print axioms AtgCheck.TagRoute.Motif.Picture.Book.Sound.saves\n#print axioms AtgCheck.Tag.contraction\n#print axioms AtgCheck.Tag.ordered_sum\n#print axioms AtgCheck.Tag.lifting\n#print axioms AtgCheck.Tag.unique\n#print axioms AtgCheck.Tag.signed\n#print axioms AtgCheck.Tag.Cost.Processor.size\n#print axioms AtgCheck.TagRoute.Hardware.permutations\n#print axioms AtgCheck.TagRoute.Hardware.controller\n#print axioms AtgCheck.Packets.complete\n#print axioms AtgCheck.Packets.preserve\n#print axioms AtgCheck.Packets.Program.unique\n#print axioms AtgCheck.Packets.regular\n#print axioms AtgCheck.Packets.Tape.fetch\n#print axioms AtgCheck.Packets.Order.nonoverlap\n#print axioms AtgCheck.TagRoute.Call.beginRun\n#print axioms AtgCheck.TagRoute.Digit.Stage.Display.terms\n#print axioms AtgCheck.TagRoute.Digit.Stage.Display.level\n#print axioms AtgCheck.TagRoute.Digit.Stage.Display.split\n#print axioms AtgCheck.TagRoute.Digit.Stage.Display.layer\n#print axioms AtgCheck.TagRoute.Digit.Stage.Action.near\n#print axioms AtgCheck.Islands.Charges.admit\n#print axioms AtgCheck.Islands.estimate\n#print axioms AtgCheck.Islands.uniform\n#print axioms AtgCheck.Islands.polynomial\n#print axioms AtgCheck.Islands.compile\n#print axioms AtgCheck.Islands.startup\n#print axioms AtgCheck.Islands.initial\n#print axioms AtgCheck.Islands.launch\n#print axioms AtgCheck.TagRoute.Digit.Stage.Display.discarded\n#print axioms AtgCheck.TagRoute.Digit.Stage.Display.wiring\n#print axioms AtgCheck.Tasks.Truth.compiled\n#print axioms AtgCheck.Tasks.Truth.query\n#print axioms AtgCheck.TagRoute.Packing.Routing.full\n#print axioms AtgCheck.TagRoute.Radix.Iteration.sorted\n#print axioms AtgCheck.TagRoute.Radix.Memory.checked\n#print axioms AtgCheck.TagRoute.Radix.Memory.signed\n#print axioms AtgCheck.Motif.Select.position\n#print axioms AtgCheck.Motif.Select.ordered\n#print axioms AtgCheck.Motif.Select.occurrence\n#print axioms AtgCheck.TagRoute.Radix.Plan.bound\n#print axioms AtgCheck.TagRoute.Scale.Valid.delayed\n#print axioms AtgCheck.TagRoute.Scale.Valid.fees\n#print axioms AtgCheck.TagRoute.Scale.Valid.summaries\n#print axioms AtgCheck.TagRoute.Hardware.amount\n#print axioms AtgCheck.TagRoute.Hardware.billed\n#print axioms AtgCheck.Fusion.family\n#print axioms AtgCheck.Fusion.prescribed\n#print axioms AtgCheck.Fusion.routed\n#print axioms AtgCheck.Fusion.Address.range\n#print axioms AtgCheck.Terminal.Catalog.rows\n#print axioms AtgCheck.Terminal.restrict\n#print axioms AtgCheck.Terminal.realize\n#print axioms AtgCheck.Terminal.ram\n#print axioms AtgCheck.Terminal.Readback.execute\n#print axioms AtgCheck.TagRoute.Traffic.Units.dyadic\n#print axioms AtgCheck.TagRoute.Hardware.Docket.of_runs\n#print axioms AtgCheck.TagRoute.Hardware.Docket.units\n#print axioms AtgCheck.TagRoute.Hardware.Fleet.cost\n#print axioms AtgCheck.TagRoute.Hardware.Fleet.enabled\n#print axioms AtgCheck.TagRoute.Hardware.Accounts.agrees\n#print axioms AtgCheck.TagRoute.Hardware.Accounts.full\n#print axioms AtgCheck.TagRoute.Hardware.Rates.uniform\n#print axioms AtgCheck.TagRoute.Hardware.Rates.budget\n#print axioms AtgCheck.TagRoute.Call.Process.execute\n#print axioms AtgCheck.TagRoute.Kernel.Patch.price\n#print axioms AtgCheck.TagRoute.Kernel.Panel.mass\n#print axioms AtgCheck.TagRoute.Kernel.Panel.price\n#print axioms AtgCheck.TagRoute.Kernel.Codec.situated\n#print axioms AtgCheck.TagRoute.Call.support\n#print axioms AtgCheck.Regular.feasible\n#print axioms AtgCheck.Regular.source\n#print axioms AtgCheck.Regular.extend\n#print axioms AtgCheck.Source.Row.score\n#print axioms AtgCheck.Source.Block.group\n#print axioms AtgCheck.Source.Expansion.compiled\n#print axioms AtgCheck.TagRoute.Call.first\n#print axioms AtgCheck.TagRoute.Call.History.Round.next\n#print axioms AtgCheck.TagRoute.Call.Program.process\n#print axioms AtgCheck.TagRoute.Call.Program.execute\n#print axioms AtgCheck.Feedback.Bridge.Placement.self\n#print axioms AtgCheck.TagRoute.Hardware.Rates.ready\n#print axioms AtgCheck.Zig.Dense.Coord.split_pair\n#print axioms AtgCheck.Zig.Dense.Coord.pair_split\n#print axioms AtgCheck.Lift.Placement.preserved\n#print axioms AtgCheck.Lift.Placement.recover\n#print axioms AtgCheck.Zig.Dense.Ten.all_products\n#print axioms AtgCheck.Zig.Dense.Ten.paired_entry\n#print axioms AtgCheck.TagRoute.Gaps.history_iff\n#print axioms AtgCheck.TagRoute.Gaps.checks\n#print axioms AtgCheck.Chain.Run.execute\n#print axioms AtgCheck.Chain.Bank.permute\n#print axioms AtgCheck.Chain.Search.charged\n#print axioms AtgCheck.Chain.Search.minimum\n#print axioms AtgCheck.Chain.Run.freeze\n#print axioms AtgCheck.Chain.freeze_paths\n#print axioms AtgCheck.Probe.Positions.connected\n#print axioms AtgCheck.Probe.Express.unique\n#print axioms AtgCheck.TagRoute.Hardware.from_gap\n#print axioms AtgCheck.TagRoute.Hardware.scales\n#print axioms AtgCheck.TagRoute.Call.Protocol.descend\n#print axioms AtgCheck.StageDescent.Series.Config.Local.builds\n#print axioms AtgCheck.Feedback.Bridge.Decoder.self\n#print axioms AtgCheck.Feedback.Bridge.Projection.depends\n#print axioms AtgCheck.Feedback.Bridge.simultaneous\n#print axioms AtgCheck.Feedback.Bridge.conditional\n#print axioms AtgCheck.Feedback.Bridge.Product.exact\n#print axioms AtgCheck.Feedback.Bridge.Product.length\n#print axioms AtgCheck.Feedback.Bridge.Dictionary.address\n#print axioms AtgCheck.Feedback.Bridge.Dictionary.eventual\n#print axioms AtgCheck.Feedback.Bridge.Processor.self\n#print axioms AtgCheck.Feedback.Bridge.Engine.universal\n#print axioms AtgCheck.Feedback.Bridge.obstruction\n#print axioms AtgCheck.Feedback.Bridge.extend\n#print axioms AtgCheck.Feedback.Bridge.Link.Guards.pair\n#print axioms AtgCheck.Feedback.Bridge.Processor.Routed.universal\n#print axioms AtgCheck.Feedback.Bridge.Processor.Routed.self\n#print axioms AtgCheck.Feedback.Bridge.Link.Fields.compile\n#print axioms AtgCheck.Feedback.Bridge.Link.Fields.size\n#print axioms AtgCheck.Feedback.Bridge.Link.Identity.Rails.compare\n#print axioms AtgCheck.Feedback.Bridge.Link.Identity.Rails.size\n#print axioms AtgCheck.TagRoute.Call.Protocol.Patch.connect\n#print axioms AtgCheck.TagRoute.Call.Protocol.Invocation.step\n#print axioms AtgCheck.Feedback.Bridge.Platform.Machine.tally\n#print axioms AtgCheck.Feedback.Bridge.Platform.supply\n#print axioms AtgCheck.Feedback.Bridge.Catalog.collect\n#print axioms AtgCheck.Feedback.Bridge.Passes.combine\n#print axioms AtgCheck.Feedback.Bridge.Display.reduce\n#print axioms AtgCheck.Feedback.Bridge.Menu.exact\n#print axioms AtgCheck.Feedback.Bridge.Menu.room\n#print axioms AtgCheck.Feedback.Bridge.Dispatch.copies\n#print axioms AtgCheck.Feedback.Bridge.Dispatch.owners\n#print axioms AtgCheck.Feedback.Bridge.Dispatch.eventual\n#print axioms AtgCheck.Feedback.Bridge.Dispatch.Load.fits\n#print axioms AtgCheck.Feedback.Bridge.Dispatch.Layout.processor\n#print axioms AtgCheck.Feedback.Bridge.Dispatch.Second.install\n#print axioms AtgCheck.Feedback.Bridge.Platform.install_eventually\n#print axioms AtgCheck.Feedback.Bridge.Platform.smaller\n#print axioms AtgCheck.Feedback.Bridge.Platform.capacity\n#print axioms AtgCheck.Feedback.Bridge.Platform.successor\n#print axioms AtgCheck.Feedback.Bridge.Platform.compile\n#print axioms AtgCheck.Feedback.Bridge.Platform.from_gap\n#print axioms AtgCheck.corrected_trace\n#print axioms AtgCheck.planar_rules\n#print axioms AtgCheck.shared_price\n#print axioms AtgCheck.shared_threshold\n#print axioms AtgCheck.price_exists\n#print axioms AtgCheck.target_price\n#print axioms AtgCheck.robust_price\n#print axioms AtgCheck.noisy_price\n#print axioms AtgCheck.Transfer.Cut.universal\n#print axioms AtgCheck.Abelian.gaussian_identity\n#print axioms AtgCheck.Abelian.cut_rank\n#print axioms AtgCheck.Abelian.digits\n#print axioms AtgCheck.Abelian.Ket.upper\n#print axioms AtgCheck.Transfer.Certificate.Fits.rounding\n#print axioms AtgCheck.Transfer.Interpolation.interpolation\n#print axioms AtgCheck.Transfer.covering\n#print axioms AtgCheck.Readable.copy_law\n#print axioms AtgCheck.BundleCut.robust\n#print axioms AtgCheck.two_error_bound\n#print axioms AtgCheck.copy_iff\n#print axioms AtgCheck.six_point\n#print axioms AtgCheck.repair_rank\n#print axioms AtgCheck.rail_accuracy\n#print axioms AtgCheck.metric_results\n");
    try w.writeAll(
        \\#print axioms AtgCheck.Acceleration.builders
        \\#print axioms AtgCheck.Acceleration.Trace.correct
        \\#print axioms AtgCheck.Acceleration.compile
        \\#print axioms AtgCheck.Acceleration.Compiler.Loop.cancel
        \\#print axioms AtgCheck.Acceleration.cofinal
        \\#print axioms AtgCheck.Cycle.RosterProof.route
        \\#print axioms AtgCheck.Feedback.Bridge.Dyadic.split
        \\#print axioms AtgCheck.Feedback.Bridge.Dyadic.pass
        \\#print axioms AtgCheck.Feedback.Bridge.Display.rational
        \\#print axioms AtgCheck.Feedback.Bridge.Display.launch
        \\#print axioms AtgCheck.Feedback.Bridge.BitTask.gate_iff
        \\#print axioms AtgCheck.Feedback.Bridge.Link.Projection.possible
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.universal
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Wiring.second
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.sources
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.targets
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Bank.mapped
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Bank.load
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Bank.total
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Bank.layout
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.target_capacity
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.demand
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.blocked
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.boundary_from_gap
        \\#print axioms AtgCheck.TagRoute.Call.Seed.runs
        \\#print axioms AtgCheck.TagRoute.Call.Seed.unity
        \\#print axioms AtgCheck.TagRoute.Call.Center.opposite
        \\#print axioms AtgCheck.TagRoute.Call.Center.bill
        \\#print axioms AtgCheck.TagRoute.Call.Center.joined
        \\#print axioms AtgCheck.TagRoute.Call.Center.patch
        \\#print axioms AtgCheck.TagRoute.Call.Center.invoke
        \\#print axioms AtgCheck.TagRoute.Call.Center.jobs
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.eventual
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.chip
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.stage
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.charge
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.machine
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.sources
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.second
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.targets
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.accuracy
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.fit
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.blocked
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.family
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.from_gap
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.cutPass
        \\#print axioms AtgCheck.Feedback.Controller.transport
        \\#print axioms AtgCheck.Feedback.correction
        \\#print axioms AtgCheck.Feedback.Bridge.Installation.requires_correction
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Bank.layoutFor
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.detectable
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.remainder
        \\#print axioms AtgCheck.Feedback.Bridge.Link.Scan.build
        \\#print axioms AtgCheck.Feedback.Bridge.Link.Scan.live
        \\#print axioms AtgCheck.Feedback.Bridge.Link.Report.compile
        \\#print axioms AtgCheck.Feedback.Bridge.Link.Report.separates
        \\#print axioms AtgCheck.Feedback.Bridge.Link.Report.channel
        \\#print axioms AtgCheck.Feedback.Bridge.Link.Report.addresses
        \\#print axioms AtgCheck.Feedback.Bridge.Link.Report.length
        \\#print axioms AtgCheck.Feedback.Bridge.Link.Report.fits
        \\#print axioms AtgCheck.Feedback.Bridge.Script.same
        \\#print axioms AtgCheck.Feedback.Bridge.Catalog.checker
        \\#print axioms AtgCheck.Feedback.Bridge.Link.scanner
        \\#print axioms AtgCheck.Feedback.Bridge.report_budget
        \\#print axioms AtgCheck.Feedback.Bridge.Socket.place
        \\#print axioms AtgCheck.Feedback.Bridge.Socket.read
        \\#print axioms AtgCheck.Feedback.Bridge.Socket.access
        \\#print axioms AtgCheck.Feedback.Bridge.Socket.capacity
        \\#print axioms AtgCheck.Feedback.Bridge.Socket.mount
        \\#print axioms AtgCheck.Feedback.Bridge.Socket.generated
        \\#print axioms AtgCheck.Feedback.Bridge.Dyadic.residue_bit
        \\#print axioms AtgCheck.Feedback.Bridge.Dyadic.position
        \\#print axioms AtgCheck.Feedback.Bridge.Dyadic.borrow
        \\#print axioms AtgCheck.Feedback.Bridge.Dyadic.Signed.extract
        \\#print axioms AtgCheck.Feedback.Bridge.BitTask.Cover.complete
        \\#print axioms AtgCheck.Feedback.Bridge.BitTask.Cover.size
        \\#print axioms AtgCheck.Feedback.Bridge.BitTask.Cover.count
        \\#print axioms AtgCheck.Feedback.Bridge.BitTask.Cover.score
        \\#print axioms AtgCheck.Feedback.Bridge.BitTask.Cover.exact
        \\#print axioms AtgCheck.Feedback.Bridge.BitTask.Cover.absolute
        \\#print axioms AtgCheck.Feedback.Bridge.BitTask.Cover.disjoint
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.read
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.cluster
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.panel
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Panel.shared
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Panel.padding
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Panel.total
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Panel.charge
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Loopback.fair
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Loopback.route
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Loopback.caps
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Loopback.fits
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Loopback.generated
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Loopback.Plan.pay
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Loopback.Plan.tests
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Loopback.Plan.install
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Sample.build
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Sample.test
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.selected
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.retained
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.run
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.installation
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.stable
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.call
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.localMachine
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.together
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.compatible
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.predicates_from_gap
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Source.card
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Source.exact
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Source.count
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Source.score
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Source.expand
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Source.recipe
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Source.ready
        \\#print axioms AtgCheck.Feedback.Bridge.Dispatch.Sample.wordValue
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.correct
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.execute
        \\#print axioms AtgCheck.Feedback.Bridge.Platform.Rig.installed
        \\
    );
    try w.writeAll("#audit_atg\n");
    try w.flush();
}

fn natVec(w: *Writer, values: []const usize) !void {
    try w.writeAll("![");
    for (values, 0..) |v, i| {
        if (i != 0) try w.writeAll(",");
        try w.print("{d}", .{v});
    }
    try w.writeAll("]");
}

fn blockIndex(w: *Writer, name: []const u8, values: []const usize, r: usize, dim: usize) !void {
    try w.print("def {s} (p : Fin {d} × Fin {d}) : Fin {d} := ![", .{ name, values.len / r, r, dim });
    for (0..values.len / r) |i| {
        if (i != 0) try w.writeAll(",");
        try natVec(w, values[i * r ..][0..r]);
    }
    try w.writeAll("] p.1 p.2\n");
}
fn matrix(w: *Writer, name: []const u8, m: atg.Matrix(i64)) !void {
    try w.print("def {s} : Matrix (Fin {d}) (Fin {d}) ℚ := !![", .{ name, m.rows, m.cols });
    for (0..m.rows) |i| {
        if (i != 0) try w.writeAll(";");
        for (m.row(i), 0..) |x, j| {
            if (j != 0) try w.writeAll(",");
            try w.print("{d}", .{x});
        }
    }
    try w.writeAll("]\n");
}

/// A product of two wires with the middle legs grouped. The local index
/// at the middle point must be decoded high digit first.
fn shared(a: Allocator, w: *Writer) !void {
    const t = atg.Target{ .sites = 3, .labels = &.{
        .{ .sites = &.{ 0, 1 }, .dim = 2 }, .{ .sites = &.{ 1, 2 }, .dim = 2 },
    } };
    var y = try t.dense(i64, a);
    defer y.deinit();
    for (y.data, 0..) |x, i| {
        try w.print("example : Tensor.tmul (Tensor.shared (Fin 2) ℕ ℤ) (Tensor.shared (Fin 2) ℕ ℤ) (![{},{}],![{},{}]) = {} := by\n  simp only [Tensor.tmul_apply, ← agree_eq_shared]\n  decide +kernel\n", .{ i / 8, (i / 4) % 2, (i / 2) % 2, i % 2, x });
    }
    for (0..3) |site| {
        var m = try y.flatten(a, &.{site});
        defer m.deinit();
        const r = try m.rank(a);
        // One identity block and the two incidence matrices of its classes.
        var rows: std.ArrayList(usize) = .empty;
        var cols: std.ArrayList(usize) = .empty;
        defer rows.deinit(a);
        defer cols.deinit(a);
        for (0..m.rows) |i| {
            const j = std.mem.indexOfScalar(i64, m.row(i), 1) orelse continue;
            if (std.mem.indexOfScalar(usize, cols.items, j) != null) continue;
            try rows.append(a, i);
            try cols.append(a, j);
        }
        if (rows.items.len != r or r != try t.cutRank(&.{site})) return error.InvalidRank;
        var u = try atg.Matrix(i64).init(a, m.rows, r);
        defer u.deinit();
        var v = try atg.Matrix(i64).init(a, r, m.cols);
        defer v.deinit();
        for (rows.items, cols.items, 0..) |i, j, k| {
            @memcpy(v.row(k), m.row(i));
            for (0..m.rows) |p| u.set(p, k, m.get(p, j));
        }
        try w.print("\nnamespace Cut{}\n", .{site});
        try matrix(w, "X", m);
        var layout = try atg.rank_proof.Blocks.init(a, t, &.{site});
        defer layout.deinit();
        try blockIndex(w, "rows", layout.rows, r, m.rows);
        try blockIndex(w, "cols", layout.cols, r, m.cols);
        try w.print("theorem layout_rank : (X.map (Rat.castHom ℂ)).rank = {d} := by\n", .{r});
        try w.writeAll(
            \\  let L := tables X rows cols (by decide +kernel) (by decide +kernel)
            \\    (by decide +kernel) (by decide +kernel) (by decide +kernel)
            \\  simpa using L.exact_rank
            \\#print axioms layout_rank
            \\
        );
        try matrix(w, "U", u);
        try matrix(w, "V", v);
        try w.print("theorem checked : X.rank = {d} := by\n  apply rank_certificate X U V ", .{r});
        try natVec(w, rows.items);
        try w.writeAll(" ");
        try natVec(w, cols.items);
        try w.print("\n  · ext i j; fin_cases i <;> fin_cases j <;> decide +kernel\n  · ext i j; fin_cases i <;> fin_cases j <;> decide +kernel\n#print axioms checked\nend Cut{}\n", .{site});
    }
}

fn widths(a: Allocator, w: *Writer) !void {
    for ([_][3]atg.Point{
        .{ .{ 0, 0 }, .{ 3, 0 }, .{ 0, 4 } },
        .{ .{ -2, 1 }, .{ 3, 1 }, .{ -2, 13 } },
        .{ .{ 0, 0 }, .{ 1, 0 }, .{ 3, 0 } },
        .{ .{ 2, 2 }, .{ 2, 2 }, .{ 2, 2 } },
    }) |xs| {
        const t = atg.Target{ .sites = 3, .labels = &.{.{ .sites = &.{ 0, 1, 2 }, .dim = 2 }} };
        const d = (try t.prices(a, &xs)).weight;
        try w.writeAll("example := binary_price_twice _ (by simp) _ (triangle_integer ");
        for (xs) |p| for (p) |x| {
            try w.print("({d}) ", .{@as(i64, @intFromFloat(x))});
        };
        for (xs, 0..) |x, i| {
            const len = atg.geometry.Plane.dist(x, xs[(i + 1) % 3]);
            if (len != @round(len)) return error.ExpectedInteger;
            try w.print("{d} ", .{@as(usize, @intFromFloat(len))});
        }
        if (2 * d != @round(2 * d)) return error.ExpectedInteger;
        try w.print("{d} (by decide) (by decide) (by decide) (by decide))\n", .{@as(usize, @intFromFloat(2 * d))});
    }
}

fn divisibility(w: *Writer) !void {
    for ([_]i32{ -10000, -4, 0, 18 }) |e| {
        const x = try atg.Dyadic.init(-3, e);
        const y = try atg.Dyadic.init(5, 3);
        const z = try x.mul(y);
        try w.print("example : Tensor.Robust.DivBy (((2:ℂ)^({d}:ℤ)*({d}:ℤ)) * ((2:ℂ)^({d}:ℤ)*({d}:ℤ))) ({d}:ℤ) := by\n  exact product_divisible ({d}) ({d}) ({d}) ({d})\n", .{ x.exp, x.m, y.exp, y.m, z.exp, x.m, y.m, x.exp, y.exp });
        try w.print("example : ({d}:ℤ) = ({d}) * ({d}) ∧ ({d}:ℤ) = ({d}) + ({d}) := by decide +kernel\n", .{ z.m, x.m, y.m, z.exp, x.exp, y.exp });
    }
}

const Q = atg.Rational;
fn rat(w: *Writer, q: Q) !void {
    try w.print("(({d}:ℚ)/{d})", .{ q.num, q.den });
}

fn exactArithmetic(a: Allocator, w: *Writer) !void {
    const K = atg.NumberField(&.{ -5, 0 });
    for ([_]K{ K.one, K.generator, .{ .coeff = .{ try Q.init(1, 2), try Q.init(1, 2) } }, .{ .coeff = .{ try Q.init(-7, 3), try Q.init(2, 7) } } }) |x| {
        try w.writeAll("example : (quadraticMatrix 5 ");
        try rat(w, x.coeff[0]);
        try w.writeAll(" ");
        try rat(w, x.coeff[1]);
        try w.writeAll(").trace = ");
        try rat(w, try x.trace());
        try w.writeAll(" := by rw [quadratic_trace]; norm_num\n");
        try w.writeAll("example : (quadraticMatrix 5 ");
        try rat(w, x.coeff[0]);
        try w.writeAll(" ");
        try rat(w, x.coeff[1]);
        try w.writeAll(").det = ");
        try rat(w, try x.norm());
        try w.writeAll(" := by rw [quadratic_norm]; norm_num\n");
    }
    // An integral perturbation of a wire. Reduce its minor before computing
    // the characteristic-zero rank. The surrounding entries need not vanish.
    var x = try atg.Matrix(i64).identity(a, 3);
    defer x.deinit();
    const shifts = [_]i64{ 3, -1, 7, 0, 3, -5, 7, -8, 2 };
    for (x.data, shifts) |*v, c| v.* -= 16 * c;
    try w.writeAll("namespace Perturbed\ndef X : Matrix (Fin 3) (Fin 3) ℤ := !![");
    for (x.data, 0..) |v, i| {
        if (i != 0) try w.writeAll(if (i % 3 == 0) ";" else ",");
        try w.print("{d}", .{v});
    }
    const rank = try x.rank(a);
    try w.print("]\ntheorem checked : (X.map (Int.castRingHom ℚ)).rank = {d} := by\n  apply le_antisymm\n  · simpa using (X.map (Int.castRingHom ℚ)).rank_le_card_width\n  · apply integral_cut X (fun i => i) (fun i => i)\n    intro i j\n    fin_cases i <;> fin_cases j <;> decide +kernel\n#print axioms checked\nend Perturbed\n", .{rank});
    const split = try atg.energy.Split.init(185, 11);
    try w.print("example : ({d}:ℕ) = ({d}-{d})*{d}^2 + {d}*({d}+1)^2 ∧ 4*{d}*{d} ≤ 4*185^2+11^2 := by decide +kernel\n", .{ split.squares(), split.fields, split.rem, split.base, split.rem, split.base, split.squares(), split.fields });
}

fn powers(a: Allocator, w: *Writer) !void {
    const t = atg.Target{ .sites = 3, .labels = &.{.{ .sites = &.{ 0, 1, 2 }, .dim = 2 }} };
    var v = try t.dense(i64, a);
    defer v.deinit();
    var p = try v.power(a, 2);
    defer p.deinit();
    for ([_]usize{ 0, 1, 7, 21, 27, 31, 34, 42, 53, 60, 63 }) |i| {
        try w.writeAll("example : Tensor.tpow (Tensor.triple ℕ ℤ) 2 ![");
        const coords = [_]usize{ i / 16, i / 4 % 4, i % 4 };
        try w.print("({d},{d},{d}),({d},{d},{d})] = {d} := by\n  simp [Tensor.triple, Fin.prod_univ_two]\n", .{ coords[0] / 2, coords[1] / 2, coords[2] / 2, coords[0] % 2, coords[1] % 2, coords[2] % 2, p.data[i] });
    }
}
fn routing(a: Allocator, w: *Writer) !void {
    const s = atg.degeneration.Split{ .u = 251, .v = 4, .h = 2 };
    for ([_]u64{ 100, 351, 602, 853 }) |x| {
        const mask: u64 = 251;
        const l: i32 = -1;
        if (try s.exceptional(x, mask, l)) return error.Exceptional;
        const src = try s.encode(x, mask, l);
        const goal = (x + mask) % s.order();
        for (0..s.v) |j| {
            const tr = try s.read(x, mask, l, @intCast(j)) orelse return error.InvalidTransition;
            const next = try s.encode(tr.out, mask, l + 1);
            try w.print("example : ({d}:ℤ) = ({d}) + ({d}) - ({d}) ∧ ({d}:ℤ) = ({d}-{d})^2 := by decide +kernel\n", .{ tr.exponent, tr.weight, next.gamma, src.gamma, tr.exponent, j, goal / s.u });
        }
        const reset = try s.reset(x, mask);
        if (!reset.ambiguous) try w.print("example : ({d}:ℤ) = 0 ∧ ({d}:ℕ) = {d} := by decide +kernel\n", .{ reset.exponent, reset.out, x });
    }
    // Concrete rail cancellation checked against the signs in (15.1–2).
    var f = try atg.Tensor(atg.Dyadic).fromSlice(a, &.{ 2, 2 }, &.{ .one, .zero, .zero, .one });
    defer f.deinit();
    var z = try f.add(a, f);
    defer z.deinit();
    var h = try f.clone(a);
    defer h.deinit();
    h.data[1] = .pow2(-19);
    h.data[2] = .pow2(20);
    var c = try z.sub(a, h);
    defer c.deinit();
    var result = try atg.rails.recover(a, 1, z, h, f, c);
    defer result.deinit();
    for (result.components.data, 0..) |part, i| {
        try w.print("example : ({d}:ℚ) = ", .{@intFromBool(i == 0 or i == 3)});
        try rat(w, try part.z.toRational());
        try w.writeAll(" + ");
        try rat(w, try part.high.toRational());
        try w.writeAll(" + ");
        try rat(w, try part.low.toRational());
        try w.writeAll(" := by norm_num\n");
    }
}

fn minor(a: Allocator, w: *Writer) !void {
    const t = atg.Target{ .sites = 2, .labels = &.{.{ .dim = 2, .sites = &.{ 0, 1 } }} };
    var z = try atg.Tensor(Q).fromSlice(a, &.{ 2, 2 }, &.{ try Q.init(-15, 2), Q.zero, Q.zero, Q.one });
    defer z.deinit();
    var g = try atg.Tensor(Q).fromSlice(a, &.{ 2, 2 }, &.{ Q.int(8), Q.zero, Q.zero, Q.zero });
    defer g.deinit();
    const proof = try atg.rank_proof.inspect(a, t, &.{0}, z, g, 1, 3);
    const det = try proof.determinant.toDyadic();
    try w.writeAll("namespace TwoErrors\n");
    for ([_]atg.Tensor(Q){ z, g }, [_]Q{ Q.int(2), try Q.init(1, 8) }, [_][]const u8{ "Z0", "G0" }) |v, c, name| {
        try w.print("def {s} : Matrix (Fin 2) (Fin 2) ℤ := !![", .{name});
        for (v.data, 0..) |x, i| {
            const scaled = try x.mul(c);
            if (scaled.den != 1) return error.NonIntegral;
            if (i != 0) try w.writeAll(if (i == 2) ";" else ",");
            try w.print("{d}", .{scaled.num});
        }
        try w.writeAll("]\n");
    }
    try w.writeAll("noncomputable def Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => 2^(-1:ℤ) * (Z0 i j : ℂ)\nnoncomputable def G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => 2^(3:ℤ) * (G0 i j : ℂ)\n");
    try w.print("theorem checked : {d} ≤ Z.rank := by\n  have h := minor_rank_bound Z G 3 1 ({d}) ({d}) (fun i j => ⟨Z0 i j, rfl⟩) (fun i j => ⟨G0 i j, rfl⟩) (by norm_num [Matrix.det_fin_two, Z, G, Z0, G0])\n  norm_num at h\n  omega\n#print axioms checked\nend TwoErrors\n", .{ proof.minor_lower, proof.valuation, @divExact(det.m - 1, 2) });
}

fn trim(w: *Writer) !void {
    const D = atg.Dyadic;
    const table = atg.modular.Table{ .entries = &.{ try D.init(-15, 0), .pow2(4), try D.init(-1, 90), .pow2(90) }, .row_exp = &.{ 0, 8 }, .col_exp = &.{ 0, 4 } };
    const result = try table.trim(3, 1);
    try w.writeAll(
        \\namespace TrimCase
        \\open Tensor.Robust
        \\noncomputable def T : Table (Fin 2) (Fin 2) Unit where
        \\  a := ![0,8]
        \\  d := ![0,4]
        \\  z := fun i j _ => !![-15,16;-(2^90),2^90] i j
        \\theorem row_bound : T.Arch := by
        \\  intro i x
        \\  fin_cases i <;> norm_num [Table.row, T, Fin.sum_univ_two]
        \\theorem divisible : T.Divisible := by
        \\  intro i j x
        \\  refine ⟨!![-15,1;-(2^90),2^86] i j, ?_⟩
        \\  fin_cases i <;> fin_cases j <;> norm_num [T]
        \\example := T.trim row_bound divisible 3 1 (by norm_num)
        \\example := trim_exact T 3 1 ()
        \\example := trim_divisible T 3 1 () divisible
        \\example := trim_small T 3 1 () row_bound (by decide)
        \\
    );
    for ([_][]const u8{ "rectangle", "upper", "lower" }, [_]D{ result.z, result.high, result.low }) |name, x| {
        try w.print("example : {s} T 3 1 () = ({d}:ℂ)*2^({d}:ℤ) := by\n  norm_num [{s}, T, Table.row, Fin.sum_univ_two]\n", .{ name, x.m, x.exp, name });
    }
    try w.writeAll("#print axioms Table.trim\n#print axioms AtgCheck.trim_small\nend TrimCase\n");
}

const Gaussian = atg.NumberField(&.{ 1, 0 });

fn gaussianData(w: *Writer, name: []const u8, x: Gaussian) !void {
    try w.print("def {s} := quadraticMatrix (-1) ", .{name});
    try rat(w, x.coeff[0]);
    try w.writeAll(" ");
    try rat(w, x.coeff[1]);
    try w.writeAll("\n");
}

/// Multiplication by the prime generator must clear each allowed local
/// denominator. A witness is supplied for each of the two coordinates.
fn cleared(w: *Writer, expr: []const u8, x: Gaussian) !void {
    const y = try x.div(Gaussian.int(4));
    for (y.coeff) |q| if (q.den != 1) return error.NonIntegral;
    try w.print("example : {s} = quadraticMatrix (-1) (4 * ({d})) (4 * ({d})) := by\n  ext i j\n  fin_cases i <;> fin_cases j <;> norm_num [goal, mv, mw, p, r, quadraticMatrix, Matrix.mul_apply, Fin.sum_univ_two]\n", .{ expr, y.coeff[0].num, y.coeff[1].num });
}

fn traceLifts(a: Allocator, w: *Writer) !void {
    const K = Gaussian;
    const O = K.Order.power;
    const unit = try atg.ideal.Lattice(K).fromOrder(O);
    const p = try K.int(2).add(K.generator);
    const r = try K.int(2).sub(K.generator);
    const v = try atg.ideal.Place(K).init(O, try unit.scale(p), 5);
    const t = try atg.ideal.Place(K).init(O, try unit.scale(r), 5);
    var f = try atg.Family(K, 1).init(a, &.{1});
    defer f.deinit();
    try f.addValues(.{0}, &.{try K.one.div(K.int(2))});
    try f.addValues(.{1}, &.{try (try K.one.add(K.generator)).div(K.int(2))});
    const x = [1]K{try K.one.div(K.int(5))};
    const xi = K.int(8);
    var u = try f.evaluate(a, x);
    defer u.deinit();
    const target = try xi.mul(u.data[0]);
    var mv = try atg.transfer.localFieldCorrection(K, 1, a, f, x, K.one, xi, v, 2, null);
    defer mv.deinit();
    var mw = try atg.transfer.localFieldCorrection(K, 1, a, f, x, K.one, xi, t, 2, null);
    defer mw.deinit();
    var X = try atg.Tensor(Q).fromSlice(a, &.{1}, &.{Q.one});
    defer X.deinit();
    var d = try atg.transfer.Transfer(K).correctedTrace(a, X, u, xi, &.{ mv, mw }, 2);
    defer d.deinit();
    const b = mv.data[0];
    const c = mw.data[0];
    try w.writeAll("namespace LiftAtFive\n");
    try gaussianData(w, "goal", target);
    try gaussianData(w, "mv", b);
    try gaussianData(w, "mw", c);
    try gaussianData(w, "p", p);
    try gaussianData(w, "r", r);
    try w.writeAll("example : goal = quadraticMatrix (-1) (8*(1/2+(1/2)*(1/5))) (8*(1/2)*(1/5)) := by norm_num [goal]\n");
    try cleared(w, "p * mv", try p.mul(b));
    try cleared(w, "r * mw", try r.mul(c));
    try cleared(w, "r * (goal - mv)", try r.mul(try target.sub(b)));
    try cleared(w, "p * (goal - mw)", try p.mul(try target.sub(c)));
    try cleared(w, "goal - mv - mw", try (try target.sub(b)).sub(c));
    try w.writeAll("example : (goal - mv - mw).trace = ");
    try rat(w, d.g.data[0]);
    try w.writeAll(" ∧ mv.trace + mw.trace = ");
    try rat(w, d.z.data[0]);
    try w.writeAll(" ∧ 1 - (goal - mv - mw).trace - (mv.trace + mw.trace) = ");
    try rat(w, d.l.data[0]);
    try w.writeAll(" := by norm_num [goal, mv, mw, quadratic_trace]\nexample := trace_divBy ");
    try rat(w, d.g.data[0]);
    try w.print(" 2 ⟨{d},by norm_num⟩\nend LiftAtFive\n", .{@divExact(d.g.data[0].num, 4)});
}

fn dy(w: *Writer, x: atg.Dyadic) !void {
    try w.print("(({d}:ℚ)*2^({d}:ℤ))", .{ x.m, x.exp });
}

fn replay(a: Allocator, w: *Writer) !void {
    const M = atg.Matrix(i64);
    var input = try M.fromSlice(a, 2, 2, &.{ 1, 2, -1, 1 });
    defer input.deinit();
    var output = try M.fromSlice(a, 2, 2, &.{ 2, 1, 1, -2 });
    defer output.deinit();
    var u = try M.fromSlice(a, 2, 1, &.{ 1, -2 });
    defer u.deinit();
    var v = try M.fromSlice(a, 1, 2, &.{ 2, 1 });
    defer v.deinit();
    const p = atg.circuit.Presentation(i64){ .memory = .{ .aux = &.{2} }, .input = input, .output = output, .steps = &.{
        .{ .phase = .A, .copy_aux = 0, .blocks = &.{ 1, 3, 2, 1 } },
        .{ .phase = .B, .copy_aux = 0, .blocks = &.{ 2, 1, 0, -1 }, .correction = .{ .u = u, .v = v } },
    } };
    _ = try atg.circuit.audit(i64, a, p, 1, 8);
    var t = try p.evaluate(a);
    defer t.deinit();
    try w.writeAll(
        \\namespace CircuitTest
        \\abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
        \\def input : Mat := !![1,2;-1,1]
        \\def output : Mat := !![2,1;1,-2]
        \\def first : Mat := !![1,3;2,1]
        \\def second : Mat := !![2,1;0,-1] + (!![1;-2] : Matrix (Fin 2) (Fin 1) ℤ) * (!![2,1] : Matrix (Fin 1) (Fin 2) ℤ)
        \\def observe (i : Fin 2) (m : Mat) : Mat := Matrix.of fun j k => if j = i then m j k else 0
        \\
    );
    for (t.data, 0..) |x, i| {
        try w.print("example : (output * slices input [observe {d} second, observe {d} first]) {d} {d} = ({d}:ℤ) := by\n  rw [slice_paths]\n  norm_num [weight, observe, first, second, input, output, Matrix.mul_apply, Fin.sum_univ_two]\n", .{ i % 2, i / 2 % 2, i / 4 % 2, i / 8, x });
    }
    try w.writeAll("end CircuitTest\n#print axioms AtgCheck.slice_paths\n#print axioms AtgCheck.stage_sum\n#print axioms AtgCheck.replay_divisible\n");
    const D = atg.Dyadic;
    const s = atg.stage.Stage{ .factors = 1, .pins_per_factor = 2, .block = .{ .hardware = .{ .bits = 3, .pins = &.{ 0, 1 }, .gates = &.{ .equal(0, 2), .equal(2, 1) } } } };
    const ds = [_]atg.stage.Descriptor{ .{ .exponent = 0, .order = &.{0}, .settings = &.{} }, .{ .exponent = 20, .order = &.{0}, .settings = &.{} }, .{ .exponent = -23, .order = &.{0}, .settings = &.{} } };
    var wire = try atg.Tensor(atg.modular.Triple).fromSlice(a, &.{ 2, 2 }, &.{ .{ .z = .one }, .zero, .zero, .{ .z = .one } });
    defer wire.deinit();
    const layer = atg.pipeline.Layer{ .hardware = s, .descriptors = &ds, .cuts = &.{.{ .bit = 2, .block = .{ .weight = 1, .entries = wire } }}, .limits = .{ .window = .{ .level = 20, .bottom = -20, .low_rate = 1, .high_rate = 1 }, .low_cap = 0, .high_cap = 0, .path_bits = 4 } };
    var orig = try s.evaluate(a, &ds);
    defer orig.deinit();
    var id = try atg.rails.identity(a, 1);
    defer id.deinit();
    var z = try id.scale(a, D.pow2(1));
    defer z.deinit();
    var c = try z.sub(a, orig);
    defer c.deinit();
    var report = try atg.pipeline.run(a, 1, z, c, &.{layer});
    defer report.deinit();
    for (report.recovery.components.data, 0..) |x, i| {
        try w.print("example : ({d}:ℚ) = ", .{@intFromBool(i % 3 == 0)});
        try dy(w, x.z);
        try w.writeAll(" + ");
        try dy(w, x.high);
        try w.writeAll(" + ");
        try dy(w, x.low);
        try w.writeAll(" ∧ ");
        try dy(w, x.high);
        try w.print(" = (2:ℚ)^20 * ({d}:ℤ) ∧ |", .{@intFromBool(i % 3 == 0)});
        try dy(w, x.low);
        try w.writeAll("| ≤ (2:ℚ)^(-18:ℤ) := by norm_num\n");
        try w.print("example : OAI.NumberTheory.HeckeWeil.Flats.Near 18 {d} ", .{@intFromBool(i % 3 == 0)});
        try dy(w, x.z);
        try w.writeAll(" := by\n  apply near_of_components 18 _ _ ");
        try dy(w, x.high);
        try w.writeAll(" ");
        try dy(w, x.low);
        try w.print("\n  · norm_num\n  · exact ⟨{d}, by norm_num⟩\n  · norm_num\n", .{4 * @as(usize, @intFromBool(i % 3 == 0))});
    }
}

/// Inspect the unscaled entries on each side of every generated step.
/// The seed program has two free choices and one ordered equality wire.
fn compression(a: Allocator, w: *Writer) !void {
    const p = atg.program.Program{ .bits = 6, .pins = &.{ 4, 1 }, .gates = &.{ .equal(4, 2), .equal(2, 1), .equal(0, 0), .pin(3, 1) } };
    var plan = try atg.compress.Plan.init(a, p);
    defer plan.deinit();
    try plan.verify(a);
    var last = try atg.compress.finish(a, plan, 1);
    defer last.deinit();
    try w.print("example : ({d}:ℕ) ≤ 16 * ({d}+{d}+1)^2 := by decide\n", .{ plan.work.summands, p.bits, p.gates.len });
    try w.print("example : Fintype.card (Fin {d} → Bool) = 1 := by rw [terminal_count]; decide\n", .{plan.residual()});
    for (last.data, 0..) |v, i| {
        try w.writeAll("example : ");
        try dy(w, v);
        try w.print(" = (if ({d}:ℕ) = {d} then 4 else 0) := by norm_num\n", .{ i / 2, i % 2 });
    }
    for (plan.steps[1..], 0..) |s, j| {
        const prev = plan.steps[j];
        var left = try prev.program.contract(a, false);
        defer left.deinit();
        var right = try s.program.contract(a, false);
        defer right.deinit();
        try w.print("example : ({d}:ℕ) + 1 = {d} ∧ ", .{ s.program.bits, prev.program.bits });
        for (left.data, right.data, 0..) |x, y, i| {
            if (i != 0) try w.writeAll(" ∧ ");
            try w.print("({d}:ℤ) = 2^{d} * ({d})", .{ x, s.exponent - prev.exponent, y });
        }
        try w.writeAll(" := by decide +kernel\n");
    }
    const network = atg.Network(i64){ .dims = &.{ 3, 2, 4 }, .outputs = &.{1}, .factors = &.{
        .{ .variables = &.{ 0, 1 }, .data = &.{ 1, 2, 3, 4, 5, 6 } },
        .{ .variables = &.{ 0, 0 }, .data = &.{ -1, 0, 0, 0, 1, 0, 0, 0, 1 } },
    } };
    var seq = try network.plan(a);
    defer seq.deinit();
    var result = try network.contractLimited(a, seq.operations);
    defer result.deinit();
    try w.print("example : ({d}:ℕ) = 4 + 2*3*(2+1) + 2*2 := by decide\n", .{seq.operations});
    for (result.data, 0..) |v, j| {
        try w.print("example : ({d}:ℤ) = 4 * (-{d} + {d} + {d}) := by decide\n", .{ v, j + 1, j + 3, j + 5 });
    }
    var optimized = try atg.accelerator.search(a, p, .{});
    defer optimized.deinit();
    try optimized.verify(a, p);
    var small = try optimized.step.program.contract(a, false);
    defer small.deinit();
    try w.print("example : ({d}:ℕ) < {d} := by decide\n", .{ optimized.after, optimized.before });
    try w.writeAll("example (T : ℕ) (pins : Fin T → Fin 4) : (∏ i, (if (pins i).val % 3 = 0 then (4:ℤ) else 0)) = ");
    try w.print("2^({d}*T) * ∏ i, (![", .{optimized.step.exponent});
    for (small.data, 0..) |v, i| {
        if (i != 0) try w.writeAll(",");
        try w.print("{d}", .{v});
    }
    try w.writeAll("] : Fin 4 → ℤ) (pins i) := by\n  apply replicate_exact (fun i : Fin 4 => if i.val % 3 = 0 then 4 else 0)\n  intro i\n  fin_cases i <;> decide\n");
    try w.writeAll("#print axioms AtgCheck.replicate_exact\n#print axioms AtgCheck.replicate_budget\n");
    try w.writeAll("#print axioms AtgCheck.bucket_exact\n#print axioms AtgCheck.bucket_bound\n");
    try w.writeAll("#print axioms AtgCheck.eliminate_bit\n#print axioms AtgCheck.contraction_chain\n#print axioms AtgCheck.planner_bigO\n#print axioms AtgCheck.stream_exact\n#print axioms AtgCheck.terminal_work\n#print axioms AtgCheck.terminal_exact\n#print axioms AtgCheck.attained\n#print axioms AtgCheck.maximum_criterion\n#print axioms AtgCheck.euclidean_flat\n#print axioms AtgCheck.hilbert_modular\n#print axioms AtgCheck.next_dimension\n#print axioms AtgCheck.near_of_components\n#print axioms AtgCheck.separator_family\n");
}

fn checkedController(a: Allocator, w: *Writer) !void {
    const samples = atg.accelerator.Samples{ .k = 1, .gap = 0.5, .flat_corners = .{ .n = 2, .data = &.{ 0, 1, 1, 0 } }, .samples = &.{.{ .n = 4, .data = &.{ 0, 1, 1, 2, 1, 0, 2, 1, 1, 2, 0, 1, 2, 1, 1, 0 } }} };
    const p = atg.program.Program{ .bits = 4, .pins = &.{ 2, 3 }, .gates = &.{ .pin(0, 0), .pin(1, 0), .pin(0, 0), .pin(1, 0), .equal(2, 3) } };
    const c = atg.certified;
    const terms = [_]c.Term{ .{ .program = p }, .{ .program = c.ones }, .{ .program = c.identity, .exponent = 1000 }, .{ .program = c.ones, .exponent = -1001 } };
    const options = [_]atg.rewire.Options{ .{ .samples = samples, .sites = &.{ 0, 1, 1, 0, 2 } }, .{ .samples = samples, .sites = &.{} }, .{ .samples = samples, .sites = &.{0} }, .{ .samples = samples, .sites = &.{} } };
    const b = try c.Budget.theorem(1, 1, 0, 0);
    var r = try atg.controller.run(a, &terms, &options, b, 16);
    defer r.deinit();
    try atg.lean_export.report(a, w, &terms, &options, b, r);
}

fn rationalMatrix(w: *Writer, name: []const u8, m: atg.Matrix(Q)) !void {
    try w.print("def {s} : Matrix (Fin {d}) (Fin {d}) ℚ := !![", .{ name, m.rows, m.cols });
    for (0..m.rows) |i| {
        if (i != 0) try w.writeByte(';');
        for (m.row(i), 0..) |x, j| {
            if (j != 0) try w.writeByte(',');
            try rat(w, x);
        }
    }
    try w.writeAll("]\n");
}

/// A triangle in three coordinates, with a repeated label, has affine
/// dimension two. Check all entries, then invoke isometry invariance for
/// arbitrary rational tensors, with both placements built from Zig data.
fn congruence(a: Allocator, w: *Writer) !void {
    var p = try atg.Matrix(Q).init(a, 4, 3);
    defer p.deinit();
    for (0..4) |i| p.set(i, i % 3, Q.one);
    var d = try atg.hilbert.distances(a, p);
    defer d.deinit();
    var frame = try atg.hilbert.realize(a, d);
    defer frame.deinit();
    try w.writeAll("\nnamespace Congruence\nopen Gram\n");
    try rationalMatrix(w, "original", p);
    try rationalMatrix(w, "reduced", frame.coeff);
    try rationalMatrix(w, "distances", d);
    try w.print("def weights : Fin {d} → ℚ := ![", .{frame.dimension()});
    for (frame.weight, 0..) |x, i| {
        if (i != 0) try w.writeByte(',');
        try rat(w, x);
    }
    try w.writeAll(
        \\]
        \\theorem d_original (i j) : squared original (fun _ => 1) i j = distances i j := by
        \\  fin_cases i <;> fin_cases j <;> norm_num [squared, Fin.sum_univ_succ, original, distances]
        \\theorem d_reduced (i j) : squared reduced weights i j = distances i j := by
        \\  fin_cases i <;> fin_cases j <;> norm_num [squared, Fin.sum_univ_succ, reduced, weights, distances]
        \\theorem check : (selectPrice _).pull (place original (fun _ => 1)) =
        \\    (selectPrice _).pull (place reduced weights) := by
        \\  apply same_price
        \\  · intro; norm_num
        \\  · intro i; fin_cases i <;> norm_num [weights]
        \\  · exact fun i j => (d_original i j).trans (d_reduced i j).symm
        \\#print axioms AtgCheck.isometry_invariant
        \\end Congruence
        \\
    );
}

fn comparison(a: Allocator, w: *Writer) !void {
    const D = atg.Dyadic;
    const M = atg.Matrix(D);
    var supply = try atg.Tensor(i64).fromSlice(a, &.{ 1, 2 }, &.{ 1, 257 });
    defer supply.deinit();
    var demand = try atg.Tensor(i64).fromSlice(a, &.{ 1, 2 }, &.{ 1, 1 });
    defer demand.deinit();
    var left = try M.fromSlice(a, 1, 1, &.{try D.init(131073, -17)});
    defer left.deinit();
    var right = try M.identity(a, 2);
    defer right.deinit();
    var maps = try atg.Maps(D).init(a, &.{&.{ left, right }});
    defer maps.deinit();
    var e = try atg.comparison.Expansion.init(a, supply, maps, 2);
    defer e.deinit();
    const f = try e.family(demand);
    const bounds = try f.bounds();
    const result = try f.check(a, e.scalars, 8);
    const h = result.guaranteed_bits orelse return error.NoBound;
    const ob = [_]i64{ 257, -1 };
    if (!try f.obstruction(&ob, 9)) return error.MissingObstruction;
    try w.writeAll("\nnamespace ShortTests\nopen OAI.NumberTheory.HeckeWeil.Flats\n");
    try matrix(w, "rows", f.rows);
    try w.print("def target : Fin 2 → ℚ := ![{d},{d}]\n", .{ f.target[0], f.target[1] });
    try w.writeAll("def scale : Fin 2 → ℚ := ![");
    for (e.scalars, 0..) |x, i| {
        if (i > 0) try w.writeByte(',');
        try w.print("({d}:ℚ)*2^({d}:ℤ)", .{ x.m, x.exp });
    }
    try w.writeAll("]\n");
    try w.print("theorem short : Stamp.Test {d} rows target := by\n", .{h});
    try w.print("  apply Comparison.test_of_near (p := {d}) (r := {d}) (k := 8) (a := scale)\n", .{ bounds.dimension_bits, bounds.target_bits });
    try w.writeAll(
        \\  · simp
        \\  · intro i
        \\    fin_cases i <;> norm_num [target] <;> exact Coeff.one
        \\  · decide
        \\  intro x
        \\  fin_cases x
        \\  · exact ⟨0, by norm_num [target, scale, rows, Fin.sum_univ_two]⟩
        \\  · exact ⟨-1, by norm_num [target, scale, rows, Fin.sum_univ_two]⟩
        \\
    );
    try w.print("def counter : Fin 2 → ℚ := ![{d},{d}]\n", .{ ob[0], ob[1] });
    try w.writeAll(
        \\theorem longer : ¬ Stamp.Test 9 rows target := by
        \\  intro h
        \\  have cf : ∀ x, Coeff 9 (counter x) := by
        \\    intro x
        \\    fin_cases x
        \\    · exact ⟨⟨257, by norm_num [counter]⟩, by norm_num [counter]⟩
        \\    · exact ⟨⟨-1, by norm_num [counter]⟩, by norm_num [counter]⟩
        \\  have eq := h counter cf (by intro i; fin_cases i <;> norm_num [dotProduct, counter, rows, Fin.sum_univ_two])
        \\  norm_num [dotProduct, counter, target, Fin.sum_univ_two] at eq
        \\#print axioms AtgCheck.Ordinary.spectral
        \\#print axioms AtgCheck.MenuPoint.laws
        \\#print axioms AtgCheck.MenuPoint.paper_spectral
        \\#print axioms AtgCheck.Cut.comparison
        \\#print axioms AtgCheck.Paper.RadixCompare.dyadic
        \\#print axioms AtgCheck.Spatial.extension
        \\#print axioms AtgCheck.Spatial.insertion
        \\#print axioms AtgCheck.Paper.of_order
        \\#print axioms AtgCheck.Paper.compare_iff
        \\#print axioms AtgCheck.Paper.belowMod_iff
        \\#print axioms AtgCheck.Comparison.uniform_iff
        \\end ShortTests
        \\namespace WideProduct
        \\
    );
    const n = @as(i128, 1) << 126;
    const net = atg.Network(i128){ .dims = &.{2}, .outputs = &.{}, .factors = &.{
        .{ .variables = &.{0}, .data = &.{ n + 1, n } },
        .{ .variables = &.{0}, .data = &.{ n - 1, -n } },
    } };
    var output = try net.contractWide(a, 7);
    defer output.deinit();
    try w.writeAll("example : (");
    for (0..2) |j| {
        if (j != 0) try w.writeAll(" + ");
        try w.print("({d}:ℚ) * ({d}:ℚ)", .{ net.factors[0].data[j], net.factors[1].data[j] });
    }
    try w.writeAll(") = ");
    var naf = try output.data[0].canonical(a);
    defer naf.deinit(a);
    try atg.lean_export.wideSum(w, naf);
    try w.writeAll(" := by norm_num\nend WideProduct\n");
}

fn repetition(a: Allocator, w: *Writer) !void {
    var rows = try atg.Matrix(i64).fromSlice(a, 3, 2, &.{ 1, -1, 1, -1, 1, -1 });
    defer rows.deinit();
    const f: atg.comparison.Family = .{ .rows = rows, .target = &.{ 1, -1 } };
    const atoms = [_]atg.wide.Atom{ .{ .m = 1, .exp = 0 }, .{ .m = 1, .exp = -240 }, .{ .m = 1, .exp = 240 } };
    const b = try atg.repetition.Block.init(a, f, &atoms, 240);
    const p = try b.plan(5, 0, 0);
    try w.writeAll("\nnamespace Repetition\nopen OAI.NumberTheory.HeckeWeil.Flats Paper\n");
    try matrix(w, "digits", rows);
    try w.print("def demand : Fin 2 → ℚ := ![{d},{d}]\n", .{ f.target[0], f.target[1] });
    try w.print("def powers : Fin 3 → ℤ := ![{d},{d},{d}]\n", .{ atoms[0].exp, atoms[1].exp, atoms[2].exp });
    try w.print("def accuracy : ℕ := {d}\n", .{b.precision});
    try w.print("theorem repeated (B : Type) [Fintype B] [Nonempty B] :\n    Stamp.Test ({d}*Fintype.card B) (Sparse.vector (t := {d}) (B := B) digits)\n      (fun x => ∏ i, demand (x i)) := by\n", .{ p.h, p.t });
    try w.print("  refine Digit.repeat_test (q := {d}) (k := accuracy) (by decide) (by decide) ?_ ?_ powers ?_ (by decide) (by decide) B\n", .{b.q});
    try w.writeAll(
        \\  · intro x
        \\    fin_cases x <;> norm_num [demand] <;> first | exact Coeff.one | exact Coeff.one.neg
        \\  · intro i x
        \\    fin_cases i <;> fin_cases x <;> norm_num [digits] <;> first | exact Coeff.one | exact Coeff.one.neg
        \\  · intro x
        \\    fin_cases x
        \\    · exact ⟨-1, by norm_num [accuracy, demand, digits, powers, Fin.sum_univ_succ]⟩
        \\    · exact ⟨1, by norm_num [accuracy, demand, digits, powers, Fin.sum_univ_succ]⟩
        \\
    );
    try w.print("theorem selector : Fintype.card (Sparse.Word {d} (Fin {d}) (Fin {d}) (Fin {d})) ≤ 2^{d} := by\n", .{ p.t, p.copies, rows.rows, rows.cols, p.selector_bits });
    try w.print("  convert! Sparse.count (I := Fin {d}) (X := Fin {d}) (t := {d}) (a := {d}) (by decide) (by decide) (Fin {d}) using 2\n", .{ rows.rows, rows.cols, p.t, p.a, p.copies });
    try w.writeAll("#print axioms repeated\nend Repetition\n");
}

fn solid(w: *Writer) !void {
    const t = try Q.init(1, 3);
    const u = try Q.init(1, 2);
    const b = atg.cube.Box{ .weights = &.{ Q.int(2), Q.int(8) } };
    const square = try b.distanceSquared(&.{ t, Q.zero }, &.{ u, Q.one });
    try w.writeAll("\nnamespace FilledBox\nopen Schanuel.CAT\nopen scoped unitInterval\ndef insideSquared : ℚ := ");
    try rat(w, square);
    try w.print("\nnoncomputable def lowerParam : I := ⟨{d}/{d}, by constructor <;> norm_num⟩\n", .{ t.num, t.den });
    try w.print("noncomputable def upperParam : I := ⟨{d}/{d}, by constructor <;> norm_num⟩\n", .{ u.num, u.den });
    try w.writeAll(
        \\theorem interpolated {X : Type} [MetricSpace X] [Space X] (a b c d : X)
        \\    (ab : dist a b^2 = 2) (ac : dist a c^2 = 8)
        \\    (ad : dist a d^2 = 10) (bc : dist b c^2 = 10)
        \\    (bd : dist b d^2 = 8) (cd : dist c d^2 = 2) :
        \\    dist (chord a b lowerParam) (chord c d upperParam)^2 = insideSquared := by
        \\  rw [Box.rectangle a b c d 2 8 ab ac (by norm_num; exact ad) (by norm_num; exact bc) bd cd]
        \\  norm_num [insideSquared,lowerParam,upperParam]
        \\#print axioms AtgCheck.Box.exclusion
        \\#print axioms AtgCheck.Box.gap_iff
        \\#print axioms AtgCheck.Box.cube
        \\#print axioms AtgCheck.Templates.bundles
        \\#print axioms AtgCheck.Templates.Batch.product
        \\end FilledBox
        \\
    );
}

fn wireWindow(a: Allocator, w: *Writer) !void {
    const S = atg.template.search;
    const I = atg.Matrix(i64);
    var d = try atg.Tensor(i64).fromSlice(a, &.{ 2, 1 }, &.{ 1, 0 });
    defer d.deinit();
    const wire = atg.Target{ .sites = 2, .labels = &.{.{ .dim = 32, .sites = &.{ 0, 1 } }} };
    var supply = try wire.dense(i64, a);
    defer supply.deinit();
    var left = try I.init(a, 2, 32);
    defer left.deinit();
    var right = try I.init(a, 1, 32);
    defer right.deinit();
    @memset(left.row(0)[0..3], 1);
    @memset(left.row(1)[0..24], 1);
    @memset(right.data, 1);
    const rows = [_]S.Row{.{ .source = supply, .width = 1, .local = &.{ left, right } }};
    const b = atg.template.Budget{ .width = 3, .low = 1, .high = 1, .extra = 2, .selector_bits = 3 };
    var p = try S.solve(a, d, &rows, b, .{});
    defer p.deinit();
    try p.verify(a, d, &rows, b);
    var dict = try S.evaluateRows(a, d, &rows, b.width);
    defer dict.deinit();
    try w.writeAll("\nnamespace TemplateCheck\nopen OAI.NumberTheory.HeckeWeil.Flats Templates\n");
    try w.writeAll("def scalar : ℚ := 0");
    for (p.terms) |t| {
        if (t.row != 0) return error.InvalidIndex;
        try w.print(" + ({d}:ℚ)*2^({d}:ℤ)", .{ t.sign, t.exponent });
    }
    try w.writeAll("\n");
    for (d.data, 0..) |v, i| {
        var t = try p.at(a, dict, i);
        defer t.deinit(a);
        try w.print("def Z{d} : ℚ := ", .{i});
        try dy(w, try t.z.toDyadic());
        try w.print("\ndef G{d} : ℚ := ", .{i});
        const hi = try t.high.toDyadic();
        try dy(w, hi);
        try w.print("\ndef L{d} : ℚ := ", .{i});
        const lo = try t.low.toDyadic();
        try dy(w, lo);
        try w.print("\nexample : Z{d} = scalar * {d} := by norm_num [Z{d},scalar]\n", .{ i, dict.get(i, 0), i });
        try w.print("theorem output{d} : Entry 1 1 2 3 ({d}) Z{d} G{d} L{d} := by\n", .{ i, v, i, i, i });
        try w.print("  refine ⟨?_,?_,?_,⟨{d},?_⟩,⟨{d},?_⟩⟩ <;> norm_num [Z{d},G{d},L{d}]\n", .{ hi.m, lo.m * (@as(i128, 1) << @intCast(lo.exp + 9)), i, i, i });
    }
    try w.writeAll("end TemplateCheck\n");
}

fn routeCertificate(a: Allocator, w: *Writer) !void {
    const r = atg.wire_plan;
    const spec = r.Problem{ .sites = 5, .demand = &.{ .{ 0, 2 }, .{ 1, 3 }, .{ 1, 1 } }, .alternatives = &.{
        &.{ .{ 0, 1 }, .{ 1, 2 }, .{ 0, 4 }, .{ 4, 2 }, .{ 0, 3 }, .{ 4, 4 } },
    } };
    var paths = try r.find(a, spec, 1, .{});
    defer paths.deinit();
    try r.emitLean(a, w, spec, paths, 1);
    const pair = r.Problem{ .sites = 3, .demand = &.{ .{ 0, 1 }, .{ 1, 2 } }, .alternatives = &.{
        &.{ .{ 1, 0 }, .{ 0, 1 } }, &.{ .{ 2, 1 }, .{ 2, 1 } },
    } };
    var p = try r.find(a, pair, 2, .{});
    defer p.deinit();
    try r.emitLean(a, w, pair, p, 2);
}

fn liftCertificate(a: Allocator, w: *Writer) !void {
    const req = atg.lift.Request{ .copies = 3, .format_bits = 1, .entry_bits = 0, .test_bits = 1, .exceptions = 1, .errors = .{ .divisible = .{ .denominator = 8 } } };
    const plan = try req.plan(8);
    const u = try Q.init(1 - 255 * 256, 256);
    const z = try plan.split(1, u);
    const values = [_]Q{ u, u };
    var v = try atg.Tensor(i64).fromSlice(a, &.{ 1, 1 }, &.{1});
    defer v.deinit();
    var f = try atg.Matrix(Q).fromSlice(a, 2, 1, &values);
    defer f.deinit();
    var g = try atg.Matrix(Q).identity(a, 1);
    defer g.deinit();
    var maps = try atg.Maps(Q).init(a, &.{&.{ f, g }});
    defer maps.deinit();
    var powers0 = try atg.lift.colors.Powers.init(a, v, maps, 3, .{});
    defer powers0.deinit();
    var rows = try atg.lift.bank.build(a, plan, powers0, &.{ 1, 1 }, &values, .{});
    defer rows.deinit();
    try w.writeAll("\nnamespace LiftCheck\nopen AtgCheck.Lift\n");
    try w.writeAll("def approx : ℚ := ");
    try rat(w, u);
    try w.writeAll("\ndef low : ℚ := ");
    try rat(w, z.low);
    try w.print("\ndef high : ℚ := {d}\n", .{z.high});
    try w.writeAll("theorem decomposition : (1:ℚ) = high + (approx + low) := by norm_num [high,approx,low]\n");
    try w.print("theorem lattice : Divides 2 {d} high ∧ Clears 2 {d} low ∧ |2^{d}*low| ≤ 1 := by\n", .{ plan.precision, req.errors.divisible.denominator, plan.precision });
    try w.writeAll("  exact ⟨⟨1,by norm_num [high]⟩,⟨-1,by norm_num [low]⟩,by norm_num [low]⟩\n");
    try w.print("theorem precision (m : ℕ) (h : {d} < 2*m) : {d} + ({d}*{d}+({d}+{d}*{d})) < {d}*m := by omega\n", .{ req.exceptions, req.copies, req.format_bits, req.copies, req.test_bits, req.entry_bits, req.copies, plan.minimum });
    try matrix(w, "rows", rows);
    try w.writeAll("def witness : Fin 8 → ℚ := ![1,-1,-1,1,-1,1,1,-1]\n");
    try w.print("theorem annihilates (i : Fin {d}) : ∑ j, rows i j * witness j = 0 := by\n", .{rows.rows});
    try w.writeAll(
        \\  fin_cases i <;> norm_num [rows,witness,Fin.sum_univ_succ]
        \\example : ∑ j, witness j * 1 = 0 := by norm_num [witness,Fin.sum_univ_succ]
        \\#print axioms annihilates
        \\#print axioms AtgCheck.Lift.absolute_limit
        \\#print axioms AtgCheck.Lift.lifting
        \\#print axioms AtgCheck.Lift.divisible_limit
        \\end LiftCheck
        \\
    );
}

fn highProfile(a: Allocator, w: *Writer) !void {
    const width = try atg.high.line(a, &.{ Q.zero, Q.int(2), Q.int(5) });
    defer a.free(width);
    const block = try atg.high.blockSize(width, try Q.init(1, 2));
    const request = atg.high.Request{ .scale = 350, .block = block, .cost = try Q.init(81, 2), .denominator = 255 };
    var profile = try atg.high.plan(a, width, &.{ 0, 0, 0, 160, 0, 2, 7, 56 }, request);
    defer profile.deinit();
    try w.writeAll("\nnamespace HighProfileCheck\nopen AtgCheck.High TensorRate.Copy\n");
    try w.print("def copies : ℕ := {d}\ndef digits : ℕ := {d}\n", .{ profile.copies, profile.selector });
    try w.print("theorem split : 350 / {d} = copies ∧ ((2+5+3+5)+5*(2+3):ℚ) ≤ {d}/2 := by norm_num [copies]\n", .{ block, block });
    try w.print("theorem selected : ⌈precisionCost (some 2) {d} / copies⌉₊ = digits := by\n", .{request.denominator.?});
    try w.writeAll("  apply selector_exact <;> norm_num [copies, digits]\n");
    for (profile.arms, width, 0..) |arm, v, i| {
        if (v.num == 0) continue;
        try w.print("theorem slots{d} : ⌈(81:ℝ)/2/copies/{d}⌉₊ = {d} := by\n", .{ i, v.num, arm.supply });
        try w.writeAll("  rw [Nat.ceil_eq_iff (by decide)]\n  norm_num [copies]\n");
    }
    try w.writeAll("theorem compares : (");
    for (profile.arms, width) |arm, v| try w.print("{d}*{d} + ", .{ v.num, arm.demand });
    try w.writeAll("0:ℚ) = ");
    try rat(w, profile.target_price);
    try w.writeAll(" ∧ (81:ℚ)/2/copies + 5*(1+3+digits) = ");
    try rat(w, profile.price_bound);
    try w.writeAll(" := by norm_num [digits,copies]\n");
    const labels = [_]atg.Label{.{ .sites = &.{ 0, 1 }, .dim = 3 }} ** 300;
    const payload = try atg.high.capacities(a, .{ .sites = 2, .labels = &labels });
    defer a.free(payload);
    try w.print("theorem grouped : ⌊Real.logb 2 ((3^300:ℕ) : ℝ) / copies⌋₊ = {d} := by\n", .{payload[3] / profile.copies});
    try w.writeAll(
        \\  apply demand_exact <;> decide +kernel
        \\#print axioms AtgCheck.High.bound
        \\#print axioms AtgCheck.High.basics
        \\#print axioms AtgCheck.High.absolute
        \\#print axioms AtgCheck.High.divisible
        \\#print axioms AtgCheck.High.example_law
        \\end HighProfileCheck
        \\
    );
}

fn motionCertificate(a: Allocator, w: *Writer) !void {
    const grid = atg.movement.grid;
    const g = try grid.Grid.init(2);
    const choices = [_]grid.Choice{
        .{ .finish = &.{false}, .weight = try Q.init(1, 2), .cost = Q.zero },
        .{ .finish = &.{true}, .weight = try Q.init(1, 2), .cost = Q.zero },
    };
    var p = try grid.Plan.init(a, g, &.{16}, &.{Q.one}, &choices, Q.one);
    defer p.deinit();
    const u = [_]usize{ 0, 2, 3, 4, 5, 6, 7, 8 };
    const v = [_]usize{ 0, 1, 2, 3, 4, 5, 6, 8 };
    const first = [_]usize{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14 };
    const tags = [_]grid.Register{ .{ .left = &first, .right = &first }, .{ .left = &u, .right = &v }, .{ .left = &.{1}, .right = &.{1} } };
    var row = try p.row(a, &.{1}, &tags, 2);
    defer row.deinit();
    const middle = try g.cut(1);
    try w.writeAll("\nnamespace MotionCheck\nopen AtgCheck.Motion\n");
    for ([_][]const usize{ &u, &v }, [_][]const u8{ "u", "v" }) |set, name| {
        try w.print("def {s} : Blade {d} {d} := ⟨{{", .{ name, middle.size, middle.degree });
        for (set, 0..) |val, i| {
            if (i > 0) try w.writeAll(",");
            try w.print("{d}", .{val});
        }
        try w.writeAll("},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide +kernel⟩⟩\n");
    }
    try w.print("def signedWeight : ℤ := {d}\n", .{row.weights[0]});
    try w.print("theorem first : down 1 {d} u v = signedWeight := by\n  rw [down_eq]\n  decide +kernel\n", .{row.input[0]});
    try w.print("theorem second : up 1 {d} u v = {d} := by\n  rw [up_eq]\n  decide +kernel\n", .{ row.input[0], row.weights[1] });
    try w.print("theorem residual : (5/8:ℚ) * signedWeight + {d} = 3/8 := by norm_num [signedWeight]\n", .{row.weights[1]});
    const s = try grid.Schedule.choose(3, Q.int(4), Q.int(3), Q.int(5), try Q.init(1, 4));
    try w.print("theorem gridBudget (n : ℕ) (hn : {d} ≤ n) : (4*(n:ℝ)/{d} + 3) * (({d}+1)*11) ≤ n/4 := by\n", .{ s.min_scale, s.blockBits(), s.m });
    try w.print("  linarith [(show ({d}:ℝ) ≤ n by exact_mod_cast hn)]\n", .{s.min_scale});
    try w.writeAll("#print axioms AtgCheck.Motion.tools\n#print axioms AtgCheck.Motion.anticommutator\n#print axioms AtgCheck.Motion.Gate.grid\nend MotionCheck\n");
}

fn fluxCertificate(a: Allocator, w: *Writer) !void {
    var b = try atg.Tensor(i64).fromSlice(a, &.{ 2, 2, 2 }, &.{ 1, 0, 0, -1, 0, 1, 1, 0 });
    defer b.deinit();
    var p = try atg.flux.optimize(2, a, b, &.{ .{ 0, 0 }, .{ 1, 0 }, .{ 0, 1 } }, .{});
    defer p.deinit();
    const c = p.catalog;
    if (c.choices.len != 3 or c.symbols.len != 4) return error.BadDecoder;
    try w.writeAll("\nnamespace FluxCheck\n");
    try w.writeAll("def symbols : Fin 4 → ℕ := ![");
    for (c.symbols, 0..) |s, j| {
        if (j > 0) try w.writeAll(",");
        try w.print("{d}", .{s.index});
    }
    try w.writeAll("]\ndef signs : Fin 4 → ℤ := ![");
    for (c.symbols, 0..) |s, j| {
        if (j > 0) try w.writeAll(",");
        try w.print("{d}", .{s.sign});
    }
    try w.writeAll("]\ndef keys : Fin 3 → Fin 2 → Fin 3 := ![");
    for (c.choices, 0..) |entry, i| {
        if (i > 0) try w.writeAll(",");
        try natVec(w, entry.legs);
    }
    try w.writeAll("]\ndef decoder : Fin 3 → Fin 4 → Fin 4 := ![");
    for (c.choices, 0..) |entry, i| {
        if (i > 0) try w.writeAll(",");
        try natVec(w, entry.inverse);
    }
    try w.writeAll("]\n");
    try w.writeAll(
        \\def bit (s : Fin 4) (j : Fin 3) := (symbols s / 2^(2-j.val)) % 2
        \\def key (i : Fin 3) (s : Fin 4) : Fin 4 :=
        \\  ⟨2 * bit s (keys i 0) + bit s (keys i 1), by unfold bit; omega⟩
        \\theorem allPairs : ∀ a b : Fin 3, a < b → ∃ i, keys i 0 = a ∧ keys i 1 = b := by decide +kernel
        \\theorem left : ∀ i s, decoder i (key i s) = s := by decide +kernel
        \\theorem right : ∀ i s, key i (decoder i s) = s := by decide +kernel
        \\theorem signed : ∀ s, signs s = if symbols s = 3 then -1 else 1 := by decide +kernel
        \\theorem even : ∀ s, (bit s 0 + bit s 1 + bit s 2) % 2 = 0 := by decide +kernel
        \\theorem correction : signs (decoder 2 3) * (-1) = 1 := by decide +kernel
        \\#print axioms AtgCheck.Flux.flux
        \\#print axioms AtgCheck.Flux.optimum
        \\#print axioms AtgCheck.Flux.Plot.discrete
        \\end FluxCheck
        \\
    );
}

fn tileCertificate(a: Allocator, w: *Writer) !void {
    const p = try atg.tiling.Plan.init(.{ .sites = 2, .labels = &.{.{ .sites = &.{ 0, 1 }, .dim = 6 }} }, 1, 1);
    const rhs = [_]usize{ 3, 4, 1, 5, 2, 2, 0, 1 };
    const given = [_]usize{ 1, 5, 3, 4, 2, 5, 4 };
    var x: [1]usize = undefined;
    var y: [14]usize = undefined;
    try p.decode(&.{1}, &rhs, &given, &x, &y);
    try w.writeAll("\nnamespace TileCheck\n");
    try w.print("def interior : ℕ := {d}\n", .{x[0]});
    try w.writeAll("def rhs : Fin 8 → ℕ := ");
    try natVec(w, &rhs);
    try w.writeAll("\ndef outside : Fin 14 → ℕ := ");
    try natVec(w, &y);
    try w.writeAll("\ndef given : Fin 7 → ℕ := ");
    try natVec(w, &given);
    try w.writeAll("\n");
    try w.writeAll(
        \\def read (c : Fin 8) (u : Fin 2) : ℕ :=
        \\  let hit := 2 ^ (2-u.val)
        \\  if c.val = hit then interior else
        \\    outside ⟨7*u.val + (if c.val < hit then c.val else c.val-1),by
        \\      have pos : 0 < hit := by unfold hit; positivity
        \\      have cap : hit ≤ 4 := (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (Nat.sub_le 2 u.val))
        \\      split <;> omega⟩
        \\theorem labels : interior < 6 ∧ ∀ i, outside i < 6 := by decide +kernel
        \\theorem inputs : ∀ i : Fin 7, outside ⟨i,by omega⟩ = given i := by decide +kernel
        \\theorem parity : ∀ c, (read c 0 + read c 1) % 6 = rhs c := by decide +kernel
        \\
    );
    var v = atg.graded.Entry{};
    defer v.deinit(a);
    try v.low.add(a, .{ .m = 1, .exp = -5 }, false);
    try v.high.add(a, .{ .m = 1, .exp = 32 }, false);
    try v.z.add(a, .{ .m = 1, .exp = 0 }, false);
    try v.z.append(a, v.low, true);
    try v.z.append(a, v.high, true);
    const rows = [_]atg.graded.Row{.{ .one = true, .value = v }};
    const plan = try atg.graded.Plan.init(a, &rows, 3, 1, v.low, .{ .B = 5, .Q = 32 });
    var r = try plan.evaluate(a, &.{ 0, 0, 0 }, 16);
    defer r.deinit(a);
    try w.print("def caps : ℕ × ℕ := ({d},{d})\n", .{ plan.bounds.cut.low, plan.bounds.cut.high });
    try w.writeAll(
        \\theorem cutoff : ∀ i : Fin 4, (i.val ≤ caps.1 ↔ 2^i.val * 32^3 < 2*35^3) ∧
        \\  (i.val ≤ caps.2 ↔ 37*i.val < 16) := by decide +kernel
        \\def l : ℚ := 1/32
        \\def z : ℚ := 1 - l - 2^32
        \\
    );
    inline for (.{ "keep", "tiny", "large" }, .{ r.value.z, r.value.low, r.value.high }) |name, value| {
        try w.print("def {s} : ℚ := ", .{name});
        try dy(w, try value.toDyadic());
        try w.writeAll("\n");
    }
    try w.writeAll(
        \\theorem keptTerms : keep = z^3 + 3*l*z^2 := by norm_num [keep,z,l]
        \\theorem tail : tiny = 3*l^2 - 2*l^3 ∧ |tiny| ≤ 1/2 := by norm_num [tiny,l,abs_of_pos]
        \\theorem recover : keep + tiny + large = 1 := by norm_num [keep,tiny,large]
        \\#print axioms AtgCheck.Volume.volume_bound
        \\#print axioms AtgCheck.Volume.Tiling.bijective
        \\#print axioms AtgCheck.Barrier.result
        \\#print axioms AtgCheck.Barrier.stability
        \\#print axioms AtgCheck.Barrier.agreement
        \\#print axioms AtgCheck.Poles.coordinate
        \\#print axioms AtgCheck.PerCopy.Sequence.prices
        \\#print axioms AtgCheck.PerCopy.Sequence.Menu.lower_bound
        \\end TileCheck
        \\
    );
}

fn substitutionCertificate(a: Allocator, w: *Writer) !void {
    const sub = atg.substitution.wide;
    const p = sub.Parameters{ .u = 2, .b = 7, .extra = 2, .max_fee = 3, .level = 4, .delta = 1, .denominator = 3 };
    const r = try p.rates();
    const prog = atg.program.Program{ .bits = 0, .pins = &.{}, .gates = &.{} };
    var v = atg.graded.Entry{};
    defer v.deinit(a);
    try v.low.add(a, .{ .m = 1, .exp = -40 }, false);
    try v.high.add(a, .{ .m = 1, .exp = 307 }, false);
    try v.z.append(a, v.low, true);
    try v.z.append(a, v.high, true);
    const rows = [_]sub.Row{.{ .one = false, .value = v }};
    const blocks = [_]sub.Block{.{ .copies = 1, .fee = 3, .rows = &rows }};
    const terms = [_]sub.Term{.{ .exterior = prog, .exponent = -12, .blocks = &blocks }};
    var out = try sub.evaluate(a, 0, &terms, p, .{});
    defer out.deinit();
    try w.writeAll(
        \\
        \\namespace SubstitutionCheck
        \\open AtgCheck.Substitution
        \\noncomputable def config : Parameters :=
        \\  ⟨2, 7/3, 1/3, 1, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
        \\
    );
    try w.print("def selectedRate : ℕ := {d}\n", .{r.high});
    try w.print("theorem lowRate : config.lowRate = {d} := by norm_num [Parameters.lowRate, config]\n", .{r.low});
    try w.writeAll("theorem highRate : config.highRate = selectedRate := by norm_num [Parameters.highRate, Parameters.highBase, lowRate, config, selectedRate, Parameters.lowRate]\n");
    try w.print("theorem bottom : config.bottom = {d} := by norm_num [Parameters.bottom, config]\n", .{r.bottom});
    try w.print("theorem budgets : config.mass = {d} ∧ config.bits = {d} := by\n  unfold Parameters.mass Parameters.bits\n  rw [Nat.floor_eq_iff' (by decide), Nat.ceil_eq_iff (by decide)]\n  norm_num [config]\n", .{ r.mass, r.path_bits });
    inline for (.{ "retained", "lo", "hi", "paths" }, .{ out.retained, out.low, out.high, out.paths }) |name, val| {
        try w.print("def {s} : ℚ := ", .{name});
        try atg.lean_export.wideSum(w, val.data[0]);
        try w.writeAll("\n");
    }
    try w.writeAll(
        \\theorem entry : retained + hi + lo = 0 ∧ paths = 1 := by norm_num [retained,hi,lo,paths]
        \\theorem kept : retained = (2:ℚ)^(-12:ℤ)*(-2^307 - (2:ℚ)^(-40:ℤ)) := by decide +kernel
        \\theorem parts : hi = (2:ℚ)^295 ∧ lo = (2:ℚ)^(-52:ℤ) := by norm_num [hi,lo]
        \\#print axioms AtgCheck.Substitution.substitution
        \\#print axioms AtgCheck.Substitution.exponent
        \\#print axioms AtgCheck.Substitution.from_template
        \\end SubstitutionCheck
        \\
    );
}

fn portCertificate(a: Allocator, w: *Writer) !void {
    const coords = [_][2]i128{ .{ 2, 25 }, .{ 2, -25 }, .{ 0, 0 }, .{ 12, 0 }, .{ 6, 3 }, .{ 6, -3 } };
    var table = try atg.Matrix(Q).init(a, 6, 6);
    defer table.deinit();
    for (coords, 0..) |x, i| for (coords, 0..) |y, j| {
        const u = x[0] - y[0];
        const v = x[1] - y[1];
        table.set(i, j, Q.int(u * u + v * v));
    };
    const energy = try atg.energy.six.evaluate(table);
    try w.writeAll("\nnamespace PortCheck\nopen AtgCheck\n");
    inline for (.{ "demand", "supply", "margin", "strong" }, .{ energy.requested, energy.supplied, energy.margin, energy.strengthened }) |name, value| {
        try w.print("def {s} : ℚ := ", .{name});
        try rat(w, value);
        try w.writeAll("\n");
    }
    try w.writeAll(
        \\theorem six : demand = 50^2/3 + 12^2 ∧
        \\    supply = 2*(8/31*629 + 4/31*500 + 40/93*45 + 16/31*45) ∧
        \\    31/16*supply = demand+margin ∧ strong = margin - 2/75*50^2 ∧ strong = 0 := by
        \\  norm_num [demand,supply,margin,strong]
        \\
    );
    const s = try atg.mesh.Schedule.init(3, 3, 3);
    try w.print("theorem schedule : Mesh.period 3 3 = {d} ∧ Mesh.depth 3 3 6 = {d} ∧ Mesh.pad 3 3 6 = {d} := by decide +kernel\n", .{ s.period, s.depth, s.padding });
    const graph = try (try atg.mesh.Shape.init(1, 1)).graph();
    const gamma = try graph.gamma();
    try w.print("def traffic : ℕ := {d}\n", .{graph.congestion()});
    try w.print("theorem capacity : (2:ℕ) * traffic * {d} = {d} * {d} := by norm_num [traffic]\n", .{ graph.degree, gamma.num, graph.vertices });
    try w.writeAll("def steps : Fin 8 → ℕ := ![");
    for (0..graph.degree) |i| try w.print("{s}{d}", .{ if (i == 0) "" else ",", try graph.shift(i) });
    try w.writeAll("]\ntheorem directions : ∀ i, 0 < steps i ∧ steps i < 16 ∧ (steps i < 4 ∨ steps i % 4 = 0) := by decide +kernel\n");
    const ws = [_]usize{ 1, 1 };
    const arcs = [_]atg.energy.Arc{
        .{ .from = 0, .to = 1, .shift = 1, .widths = &ws },
        .{ .from = 1, .to = 0, .shift = 0, .widths = &ws },
        .{ .from = 0, .to = 1, .shift = 1, .widths = &ws },
        .{ .from = 1, .to = 0, .shift = 1, .widths = &ws },
    };
    const old = atg.energy.Layout{ .bases = 2, .lanes = 2, .arcs = &arcs };
    var plan = try atg.restore.compile(a, old, .{});
    defer plan.deinit();
    const map = try plan.bitMap(a, old, 16);
    defer a.free(map);
    if (map.len != 16) return error.InvalidCertificate;
    try w.writeAll("def origin : Fin 16 → Fin 8 := ![");
    for (map, 0..) |v, i| try w.print("{s}{d}", .{ if (i == 0) "" else ",", v });
    try w.writeAll("]\ndef pick : Fin 8 → Fin 16 := ![");
    for (0..8) |i| try w.print("{s}{d}", .{ if (i == 0) "" else ",", std.mem.indexOfScalar(usize, map, i) orelse return error.InvalidCertificate });
    try w.writeAll(
        \\]
        \\theorem inverse : ∀ i, origin (pick i) = i := by decide +kernel
        \\def wires : Ports.Assignment (Fin 8) (Fin 16) := ⟨origin,pick,inverse⟩
        \\theorem full {C : Type} [Fintype C] (F : (Fin 8 → C) → ℚ) :
        \\    (∑ y : Fin 16 → C, if wires.agrees y then F (y ∘ wires.first) else 0) =
        \\      ∑ x, F x := wires.contraction F
        \\#print axioms AtgCheck.Six.price
        \\#print axioms AtgCheck.Mesh.construct
        \\#print axioms AtgCheck.Ports.Routes.comparison
        \\#print axioms AtgCheck.Ports.restore
        \\#print axioms AtgCheck.Cycle.compressed
        \\#print axioms AtgCheck.Acceleration.Certified.split
        \\#print axioms AtgCheck.Acceleration.self_application
        \\end PortCheck
        \\
    );
}

fn wideRails(a: Allocator, w: *Writer) !void {
    const x = 1_000_000_000_000;
    const layers = [_]atg.pipeline.WideLayer{
        .{ .hardware = .{ .factors = 1, .pins_per_factor = 2, .block = .{ .hardware = .{ .bits = 132, .pins = &.{ 0, 1 }, .gates = &.{.equal(0, 1)} } } }, .descriptors = &.{
            .{ .exponent = -130, .order = &.{0}, .settings = &.{} },
            .{ .exponent = x, .order = &.{0}, .settings = &.{} },
            .{ .exponent = -x, .order = &.{0}, .settings = &.{} },
        }, .parameters = .{ .u = 135, .b = 1, .delta = 1, .max_fee = 1, .level = 100, .extra = 0 } },
        .{ .hardware = .{ .factors = 1, .pins_per_factor = 2, .block = .{ .hardware = atg.certified.identity } }, .descriptors = &.{.{ .exponent = 0, .order = &.{0}, .settings = &.{} }}, .parameters = .{ .u = 1, .b = 1, .delta = 1, .max_fee = 1, .level = 1, .extra = 0 } },
    };
    var z = try atg.rails.identityWide(a, 1);
    defer z.deinit();
    try z.shiftInPlace(1);
    var c = try atg.rails.identityWide(a, 1);
    defer c.deinit();
    for ([_]usize{ 0, 3 }) |i| {
        try c.data[i].add(a, .{ .m = 1, .exp = x + 130 }, true);
        try c.data[i].add(a, .{ .m = 1, .exp = 130 - x }, true);
    }
    const cap = 10_000_000;
    var r = try atg.pipeline.runWide(a, 1, z, c, &layers, cap);
    defer r.deinit();
    var fast = try layers[0].hardware.evaluateWide(a, layers[0].descriptors, cap);
    defer fast.deinit();
    var stage = try layers[1].hardware.evaluateWide(a, layers[1].descriptors, cap);
    defer stage.deinit();
    try atg.lean_export.recovery(a, w, 1, z, fast, stage, r.recovery);
}

fn sortedCertificate(a: Allocator, w: *Writer) !void {
    const Row = struct {
        key: usize,
        source: usize,
        fn less(x: @This(), y: @This()) bool {
            return x.key < y.key;
        }
    };
    var rows: [19]Row = undefined;
    for (&rows, 0..) |*r, i| r.* = .{ .key = (2 * i + 1) % 5, .source = i };
    const stats = try atg.columnsort.sort(Row, a, &rows, 16, Row.less);
    var inv: [19]usize = undefined;
    try w.writeAll("\nnamespace LiftSorter\nopen AtgCheck.Column\ndef sortedIdx : Fin 19 → Fin 19 := ![");
    for (rows, 0..) |r, i| {
        inv[r.source] = i;
        try w.print("{s}{d}", .{ if (i == 0) "" else ",", r.source });
    }
    try w.writeAll("]\ndef undo : Fin 19 → Fin 19 := ![");
    for (inv, 0..) |r, i| try w.print("{s}{d}", .{ if (i == 0) "" else ",", r });
    try w.writeAll(
        \\]
        \\def key (i : Fin 19) := (2*i.val+1)%5
        \\theorem inverse : ∀ i, undo (sortedIdx i) = i := by decide +kernel
        \\def perm : Equiv.Perm (Fin 19) := ⟨sortedIdx,undo,inverse,by decide +kernel⟩
        \\theorem stable_order : perm = Tuple.sort key := by
        \\  apply Tuple.eq_sort_iff.mpr
        \\  constructor
        \\  · change ∀ i j : Fin 19, i ≤ j → key (sortedIdx i) ≤ key (sortedIdx j)
        \\    decide +kernel
        \\  · change ∀ i j : Fin 19, i < j → key (sortedIdx i) = key (sortedIdx j) → sortedIdx i < sortedIdx j
        \\    decide +kernel
        \\
    );
    try w.print("def cost : Work := ⟨{d},{d},{d},{d}⟩\n", .{ stats.calls, stats.call_layers, stats.permuted, stats.depth });
    try w.print("theorem positions : cost.calls * 16 + cost.permuted = {d} := by decide +kernel\n", .{stats.positions});
    try w.writeAll(
        \\theorem planned : Plan 4 5 cost :=
        \\  Plan.lift (a:=1) (h:=4) Plan.base (by decide) (by decide) (.inl rfl)
        \\#print axioms AtgCheck.Column.lifting
        \\end LiftSorter
        \\
    );
}

fn compactCertificate(a: Allocator, w: *Writer) !void {
    var p = try atg.compaction.search(a, 10, 8, .{ .front = 2, .main_degree = 2, .reserve_degree = 2, .threshold = 2 }, .{});
    defer p.deinit();
    try p.verify(a);
    const g = p.owned.graph;
    const mask = [_]bool{ true, true, true, true, false, false, false, false, false, false };
    var out = try g.solve(a, &mask);
    defer out.deinit();
    try out.verify(a, g, &mask);
    try w.writeAll("\nnamespace CompactCheck\nopen AtgCheck.Compact\n");
    for ([_][]const u8{ "mainBank", "rearBank" }, [_][]const usize{ g.main, g.reserve }, [_]usize{ g.front, g.outputs - g.front }) |name, table, width| {
        try w.print("def {s} : Table 10 {d} 2 := ![", .{ name, width });
        for (0..10) |i| try w.print("{s}![{d},{d}]", .{ if (i == 0) "" else ",", table[2 * i], table[2 * i + 1] });
        try w.writeAll("]\n");
    }
    try w.writeAll("def packedIdx : Fin 4 → Fin 8 := ![");
    for (out.output[0..4], 0..) |v, i| try w.print("{s}{d}", .{ if (i == 0) "" else ",", v.? });
    try w.writeAll(
        \\]
        \\theorem unique_output : ∀ i j, packedIdx i = packedIdx j → i = j := by decide +kernel
        \\theorem edges : ∀ i, Linked mainBank rearBank (Fin.castLE (by decide : 4 ≤ 10) i) (packedIdx i) := by
        \\  unfold Linked
        \\  decide +kernel
        \\
    );
    try w.print("theorem operations : ({d} : ℕ) ≤ 4 * (2 + 2*2) ∧ ({d} : ℕ) ≤ 6 := by decide +kernel\n", .{ out.work.edgeVisits(), out.work.queued });
    try w.writeAll(
        \\#print axioms AtgCheck.Compact.real_ratio
        \\#print axioms AtgCheck.Compact.work
        \\#print axioms AtgCheck.Compact.two_banks
        \\end CompactCheck
        \\
    );
}

fn shrinkCertificate(a: Allocator, w: *Writer) !void {
    const six = atg.energy.six;
    const g = try atg.grid.Advice.init(&six.demand, &six.supply, six.J, try Q.init(63, 32));
    try g.verify();
    const placement = [6]i128{ 0, 6, 2, 8, 3, 4 };
    var y: [2]Q = undefined;
    var z: [8]Q = undefined;
    for (six.demand, &y) |edge, *v| {
        const delta = placement[edge.u] - placement[edge.v];
        v.* = Q.int(delta * delta);
    }
    for (six.supply, &z) |edge, *v| {
        const delta = placement[edge.u] - placement[edge.v];
        v.* = Q.int(delta * delta);
    }
    const row = try g.select(a, &y, &z);
    defer a.free(row);
    var d = try atg.grid.Demand.init(a, &six.demand, &.{ 13, 17 }, g.denominator, g.denominator);
    defer d.deinit();
    try w.writeAll("\nnamespace ShrinkCheck\nopen AtgCheck.Shrink AtgCheck.Widths\n");
    try w.print("def subdivisions : Fin 4 → ℕ := ![{d},{d},{d},{d}]\n", .{ atg.shrink.parts[0], atg.shrink.parts[1], atg.shrink.parts[2], atg.shrink.parts[3] });
    try w.print("def denominator : ℕ := {d}\nnoncomputable def radius : ℝ := {d}/{d}\n", .{ g.denominator, g.radius.num, g.radius.den });
    try w.print("def demandBits : Fin 2 → ℕ := ![{d},{d}]\ndef supplyBits : Fin 8 → ℕ := ![", .{ d.grid[0], d.grid[1] });
    for (row, 0..) |v, i| try w.print("{s}{d}", .{ if (i == 0) "" else ",", v });
    try w.writeAll(
        \\]
        \\theorem restored : ∀ i, subdivisions i = ports i := by decide +kernel
        \\theorem inside : supplyBits ∈ net AtgCheck.Motif.q denominator radius := by
        \\  change E AtgCheck.Motif.q (decode denominator supplyBits) ≤ radius^2
        \\  norm_num [E,AtgCheck.Motif.q,Fin.sum_univ_succ,decode,denominator,radius,supplyBits]
        \\theorem winner : (∑ i, demandBits i * (![6,6] : Fin 2 → ℕ) i) ≤
        \\    ∑ i, supplyBits i * (![2,3,1,4,4,2,2,5] : Fin 8 → ℕ) i := by
        \\  norm_num [Fin.sum_univ_succ,demandBits,supplyBits]
        \\#print axioms AtgCheck.Motif.six
        \\#print axioms AtgCheck.Widths.pin
        \\#print axioms AtgCheck.Widths.occurrence
        \\#print axioms AtgCheck.Shrink.shrink
        \\end ShrinkCheck
        \\
    );
}
