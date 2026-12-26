import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Copy
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final
import OAI.NumberTheory.Transcendence.Tensor.Robust.NoisyPrice
import OAI.NumberTheory.Transcendence.Tensor.Flat.Complete
import OAI.NumberTheory.Transcendence.Tensor.Flat.Laws
import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
import AtgCheck.Blocks

/-! Assemble the OpenAI tensor results using their published assembly
interfaces. In particular, no price obstruction is added as an axiom. -/
namespace AtgCheck
open OAI.NumberTheory.Transcendence Tensor

theorem no_crossing : Diagonal.NoCrossing := by
  let _ := Diagonal.HasNames.assemblyStep
  let _ := Diagonal.HasPanelCert.assemblyStep
  let _ := Diagonal.HasOpenLift.assemblyStep
  let _ := Diagonal.SparseGenus.assemblyStep
  let _ := Diagonal.HasSeparator.assemblyStep
  let _ := Diagonal.Graded.Numeric.assemblyStep
  let _ := Diagonal.HasMeso.assemblyStep
  exact Diagonal.NoCrossing.assemblyStep Diagonal.Host.assemblyStep
    Diagonal.CrossingImpliesPatch.assemblyStep Diagonal.PatchImpliesCompression.assemblyStep
    Diagonal.CompressionImpliesPhaseA.assemblyStep Diagonal.Recut.assemblyStep

theorem block_obstruction : BlockObstruction :=
  @Tropical.assemblyStepBlock WireGeometry.PriceGeometry.assemblyStep
    WireGeometry.MetricResults.assemblyStep no_crossing

theorem robust_price : RobustPrice :=
  @RobustPrice.assemblyStep block_obstruction

theorem noisy_price : Robust.NoisyPrice :=
  @Robust.NoisyPrice.assemblyStep block_obstruction

theorem flat_laws : Flat.Laws := by
  let _ := WireGeometry.PriceGeometry.assemblyStep
  let _ := WireGeometry.MetricResults.assemblyStep
  exact @Flat.Laws.assemblyStep Arith.TransferLaws.assemblyStep Flat.assemblyStepComplete block_obstruction

theorem flat_semantics : Flat.Semantics :=
  @Flat.Semantics.assemblyStep flat_laws

theorem price_exists : Nonempty SensorTwo.FlatTest :=
  @Flat.Laws.flat_exists flat_laws

theorem target_price (t : Flat.Target) (v : SensorTwo.FlatTest) :
    v.ρ t.layout (fun x => t.Y x) = (2 : ℝ) ^ t.cost :=
  @Flat.Laws.targetPrice flat_laws t v

open scoped Matrix.Norms.Frobenius in
theorem energy_matrix {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    Robust.energy (fun x : m × n => A x.1 x.2) = ‖A‖^2 :=
  (frobenius_entries A).symm


open PeriodRelations.TensorCost

theorem planar_rules : Rules := by
  let _ := WireGeometry.PriceGeometry.assemblyStep
  let _ := WireGeometry.MetricResults.assemblyStep
  exact @rules Flat.assemblyStepComplete block_obstruction

/-- The half-perimeter normalization of the product price computed by
Target.prices. Every OpenAI flat test has this value. -/
theorem shared_price (t : Flat.Target) (v : SensorTwo.FlatTest) :
    Real.logb 2 (v.ρ t.layout (fun x => t.Y x)) =
      ∑ i, Δ (t.label i).S * Real.logb 2 (t.label i).size := by
  rw [target_price, Real.logb_rpow (by norm_num) (by norm_num)]
  simp_rw [Sweep.formula]
  rfl

/-- In the convention where FTP means an upper bound for every flat test,
the sharp threshold is attained. -/
theorem shared_threshold (t : Flat.Target) (c : ℝ) :
    Flat.FTP t.layout (fun x => t.Y x) c ↔ t.cost ≤ c := by
  constructor
  · intro h
    obtain ⟨v⟩ := price_exists
    have hv := h v
    rwa [target_price, Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)] at hv
  · intro h v
    rw [target_price]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- The scalar bound used by copyUpper for readable labels. -/
theorem readable_bound {X A : Type} [Finite X] [Finite A] [Nonempty X] [Nonempty A]
    {L : Layout Plane X} {t : X → ℂ} {f : X → A} {S : Finset Plane} {c : ℝ}
    (ht : Flat.FTP L t c) (hS : S.Nonempty) (hr : readable L t f S)
    (h : ℕ) (hh : (f '' Function.support t).ncard ≤ h) (S' : Finset Plane) :
    Flat.FTP (L.prod (broadcast S' A)) (extended t f S')
      (c + (Δ (S ∪ S') - Δ S) * Real.logb 2 h) :=
  planar_rules.copy ht hS hr h hh S'


open scoped Classical in
noncomputable def oneLabel (S : Finset Plane) (h : S.Nonempty) : Flat.Target where
  n := 1
  label := fun _ => ⟨S, h, 2, by decide⟩

open scoped Classical in
theorem one_label_price (S : Finset Plane) (h : S.Nonempty) (v : SensorTwo.FlatTest) :
    Real.logb 2 (v.ρ (oneLabel S h).layout (fun x => (oneLabel S h).Y x)) = Δ S := by
  rw [shared_price]
  change (∑ _ : Fin 1, Δ S * Real.logb 2 ((2:ℕ):ℝ)) = Δ S
  norm_num

end AtgCheck
