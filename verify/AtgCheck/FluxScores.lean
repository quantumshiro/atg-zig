import AtgCheck.FluxFan

/-! Integrable flux away from the exceptional walls. No restriction on
the values assigned to the measure-zero set of ties. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
open DiagonalPrice
variable {I S U E K : Type} {D : I → Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def score (D : I → Type) (x : I → E) (J : Finset I) (g : E) :=
  ∑ i ∈ J, bits (D i) * ⟪x i,g⟫

section
variable [Fintype I] (D : I → Type) (x : I → E)
    {L B : ℝ} (hl : ∑ i, bits (D i) ≤ L) (hx : ∀ i, ‖x i‖ ≤ B)

include hl hx in
lemma score_bound (hB : 0 ≤ B) (J : Finset I) (g : E) :
    |score D x J g| ≤ L * (B * ‖g‖) := by
  have cut := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
    (fun i _ _ => bits_nonneg (D i))).trans hl
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right cut (mul_nonneg hB (norm_nonneg g)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (bits_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _))) (bits_nonneg _)

include hl hx in
lemma vary (hB : 0 ≤ B) (J : Finset I) {g v : E} {η : ℝ} (near : ‖g-v‖ ≤ η) :
    score D x J g ≤ score D x J v + L * (B * η) := by
  have hL := (Finset.sum_nonneg (fun i _ => bits_nonneg (D i))).trans hl
  have est := (le_abs_self _).trans ((score_bound D x hl hx hB J (g-v)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left near hB) hL))
  simp only [score,inner_sub_right,mul_sub,Finset.sum_sub_distrib] at est
  exact sub_le_iff_le_add'.mp est

end

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {walls : Finset E} {μ : Measure E}

omit [BorelSpace E] in
lemma typical (ang : Angular E μ) (nw : 0 ∉ walls) :
    ∀ᵐ g ∂μ, g ∈ directions E walls := by
  have avoid : ∀ᵐ g ∂μ, ∀ v : walls, ⟪v.val,g⟫ ≠ 0 :=
    ae_all_iff.mpr fun v => ang.regular _ (by rintro h; exact nw (h ▸ v.prop))
  filter_upwards [ang.unit,avoid] with g unit h using ⟨unit,fun w hw => h ⟨w,hw⟩⟩

omit [FiniteDimensional ℝ E] in
lemma measurable_directions (walls : Finset E) : MeasurableSet (directions E walls) := by
  have eq : directions E walls = {g : E | ‖g‖ = 1} ∩
      ⋂ v : walls, {g | ⟪v.val,g⟫ ≠ 0} := by
    ext g
    simp [directions]
  rw [eq]
  apply MeasurableSet.inter (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  exact MeasurableSet.iInter fun v => (measurableSet_eq_fun
    (show Measurable (fun g : E => ⟪v.val,g⟫) by fun_prop) measurable_const).compl

theorem integrable_score (ang : Angular E μ) (nw : 0 ∉ walls)
    [Fintype I] (D : I → Type) (x : I → E)
    {L B : ℝ} (hl : ∑ i, bits (D i) ≤ L) (hx : ∀ i, ‖x i‖ ≤ B) (hB : 0 ≤ B)
    (inc : E → Finset I)
    (loc : ∀ g ∈ directions E walls, ∀ᶠ v in 𝓝[directions E walls] g, inc v = inc g) :
    Integrable (fun g => score D x (inc g) g) μ := by
  have cont : ContinuousOn (fun g => score D x (inc g) g) (directions E walls) := by
    intro g hg
    have c : Continuous (score D x (inc g)) := by unfold score; fun_prop
    refine c.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [loc g hg] with v same
      simp [same]
    rfl
  have meas := cont.aestronglyMeasurable (μ := μ) (measurable_directions _)
  rw [Measure.restrict_eq_self_of_ae_mem (typical ang nw)] at meas
  have := ang.finite
  apply Integrable.of_bound meas (L*B)
  filter_upwards [ang.unit] with g hg
  simpa [Real.norm_eq_abs,hg] using score_bound D x hl hx hB (inc g) g

end AtgCheck.Flux
