import OAI.NumberTheory.Transcendence.TensorRate.TriangleWidthLawProofs
import AtgCheck.ModularLaws
import OAI.NumberTheory.Transcendence.TensorRate.Recession
import OAI.NumberTheory.Transcendence.TensorRate.MinimalPrice
import OAI.NumberTheory.Transcendence.TensorRate.LogApprox

/-! Discharge the upstream prerequisites with the proved modular laws.
No global instances are installed. -/
namespace AtgCheck.Spatial
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
local instance : ModularLaws := MenuPoint.laws
local instance : PriceHull := PriceHull.of_prerequisites
local instance : Laws := Laws.hwAssembled
local instance : Recession := Recession.of_prerequisites
local instance : PlaneCompactness := PlaneCompactness.of_prerequisites

theorem triangle : TriangleWidthLaw := TriangleWidthLaw.holds

theorem joint : JointConvexity := JointConvexity.of_prerequisites
theorem cat : SpatialCAT := SpatialCAT.of_prerequisites
theorem extension : SpatialExtension := SpatialExtension.of_prerequisites
theorem stability : SpatialStability := SpatialStability.of_prerequisites
theorem insertion : SegmentInsertion := SegmentInsertion.of_prerequisites
theorem scaling : ScalingLaws := ScalingLaws.of_prerequisites
theorem dilation : FlatDilation := FlatDilation.of_prerequisites
theorem lower_dilation : LowerDilation := LowerDilation.of_prerequisites
theorem minimal : Planar := Planar.of_prerequisites
theorem compact_approx : CompactApprox := CompactApprox.of_prerequisites
theorem point_approx : PointApprox := PointApprox.of_prerequisites
theorem semiring : SemiringSpectrum := SemiringSpectrum.of_prerequisites
theorem rank_bounds : RankBounds := RankBounds.of_prerequisites

end AtgCheck.Spatial
