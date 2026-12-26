import AtgCheck.AppScoredGaussian

/-! Centering cancels exactly in an antithetic pair. Both signs
use the same vector, and each sign uses it for all columns. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
variable {K I R : Type} [Field K] [Fintype I] [Fintype R] {v : Columns K I R} (hv : spans v)
  (b : I → Pos E) {ρ : ℝ}


def center (b : I → Pos E) (a : E) (i : I) : Pos E := ((b i).1 - a,(b i).2)

def paired (hv : spans v) (b : I → Pos E) (a z : E) :=
  (basisMax v hv (center b a) z + basisMax v hv (center b a) (-z)) / 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma centered_max (a z : E) :
    basisMax v hv (center b a) z = basisMax v hv b z + Fintype.card R * (-⟪z,a⟫) := by
  have e : weights (center b a) z = fun i => weights b z i + (-⟪z,a⟫) := by
    funext i
    simp [weights,pay,center,inner_sub_right]
    ring
  rw [basisMax,e,optimum_shift]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma paired_eq (a z : E) :
    paired hv b a z = (basisMax v hv b z + basisMax v hv b (-z)) / 2 := by
  rw [paired,centered_max,centered_max,inner_neg_left]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma max_control (h : ∀ i, ‖(b i).1‖ ≤ ρ) (z w : E) :
    basisMax v hv b z ≤ basisMax v hv b w + Fintype.card R * ρ * ‖z-w‖ := by
  rw [mul_assoc]
  refine optimum_dist hv fun i => ?_
  have u := (real_inner_le_norm (z-w) (b i).1).trans
    (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))
  simp only [weights,pay]
  rw [inner_sub_left,mul_comm] at u
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem paired_dist (a : E) (h : ∀ i, dist (b i).1 a ≤ ρ) (z w : E) :
    |paired hv b a z - paired hv b a w| ≤ Fintype.card R * ρ * ‖z-w‖ := by
  have c (i) : ‖(center b a i).1‖ ≤ ρ := (dist_eq_norm ..).symm.trans_le (h i)
  have f := max_control hv (center b a) c z w
  have g := max_control hv (center b a) c (-z) (-w)
  have t := max_control hv (center b a) c w z
  have u := max_control hv (center b a) c (-w) (-z)
  rw [neg_sub_neg,norm_sub_rev] at g
  rw [norm_sub_rev] at t
  rw [neg_sub_neg] at u
  unfold paired
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma max_int {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → E} (hf : Integrable f μ) : Integrable (fun x => basisMax v hv b (f x)) μ :=
  optimum_int hv (f := fun i x => pay (b i) (f x)) fun i =>
    (hf.inner_const (b i).1).add (integrable_const _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma paired_int {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → E} (hf : Integrable f μ) (a : E) :
    Integrable (fun x => paired hv b a (f x)) μ :=
  ((max_int hv (center b a) hf).add (max_int hv (center b a) hf.neg)).div_const _

lemma paired_expectation (a : E) :
    (∫ w, paired hv b a (draw w) ∂joint E) = meanBasis (vectorLaw E) v hv b := by
  have p : Integrable (paired hv b a) (vectorLaw E) := paired_int hv b vector_moment a
  rw [← integral_map draw_meas.aemeasurable p.aestronglyMeasurable]
  change (∫ z, paired hv b a z ∂vectorLaw E) = _
  have q : Integrable (basisMax v hv b) (vectorLaw E) := max_int hv b vector_moment
  have g : Integrable (fun z => basisMax v hv b (-z)) (vectorLaw E) := max_int hv b (vector_moment (E := E)).neg
  let neg := LinearIsometryEquiv.neg ℝ (E := E)
  have inv : (vectorLaw E).map neg = vectorLaw E := logistic_vector.invariant neg
  have e : (∫ z, basisMax v hv b (-z) ∂vectorLaw E) = ∫ z, basisMax v hv b z ∂vectorLaw E := by
    have j : AEStronglyMeasurable (basisMax v hv b) ((vectorLaw E).map neg) :=
      inv.symm ▸ q.aestronglyMeasurable
    exact (integral_map neg.continuous.measurable.aemeasurable j).symm.trans (by rw [inv])
  simp only [paired_eq,integral_div]
  rw [integral_add q g,e,meanBasis]
  ring

end AtgCheck.Scored.Mixture
