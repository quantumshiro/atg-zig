import AtgCheck.AppScoredBatch

/-! A distribution-free confidence radius for the ideal independent
trials. This is a bound on the deviation from the B.1 expectation
and does not require an asymptotic normal approximation. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
variable {K I R : Type} [Field K] [Fintype I] [Fintype R] {v : Columns K I R} (hv : spans v)
  (b : I → Pos E) {ρ : ℝ}


variable {p m : ℕ} {α : ℝ}

lemma batch_confidence {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {V : ℝ} (h : MemLp f 2 μ) (hv : variance f μ ≤ V)
    (hp : 0 < p) (ha : 0 < α) :
    batch μ p {w | Real.sqrt (V / p / α) < |average f w - ∫ x, f x ∂μ|} ≤ ENNReal.ofReal α := by
  rcases (variance_nonneg _ _).trans hv |>.eq_or_lt with e|v
  · have z : variance (average f) (batch μ p) = 0 := by
      rw [avg_variance h hp,le_antisymm (hv.trans_eq e.symm) (variance_nonneg _ _),zero_div]
    have a := ae_eq_integral_of_variance_eq_zero (avg_mem h p) z
    rw [avg_mean h hp,ae_iff] at a
    refine le_trans (measure_mono ?_) (a.le.trans bot_le)
    intro w hw eq
    simp [eq] at hw
    exact (not_lt_of_ge (Real.sqrt_nonneg _)) hw
  have ht : 0 < V / p / α := by positivity
  refine le_trans (measure_mono ?_)
    ((avg_chebyshev h hp (Real.sqrt_pos.mpr ht)).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro w hw
    simp only [Set.mem_ofPred_eq] at hw ⊢
    exact hw.le
  rw [Real.sq_sqrt ht.le,div_le_iff₀ ht,mul_div_cancel₀ _ ha.ne']
  exact div_le_div_of_nonneg_right hv (by positivity)

def radius (r d p m : ℕ) (ρ α : ℝ) :=
  biasBound r d m ρ + Real.sqrt (varianceBound r d ρ / p / α)

theorem confidence (a : E) (hρ : 0 ≤ ρ) (h : ∀ i, dist (b i).1 a ≤ ρ)
    (hm : 0 < m) (hp : 0 < p) (ha : 0 < α) :
    batch (joint E) p {w |
      radius (Fintype.card R) (Module.finrank ℝ E) p m ρ α <
        |average (trial hv b a m) w - meanBasis (vectorLaw E) v hv b|} ≤ ENNReal.ofReal α := by
  obtain ⟨mem,le⟩ := trial_variance hv b m a h
  refine le_trans (measure_mono ?_) (batch_confidence mem le hp ha)
  intro w hw
  have y := tail_bias hv b a hρ h hm
  have t := abs_sub_le (average (trial hv b a m) w) (expected hv b a m)
    (meanBasis (vectorLaw E) v hv b)
  simp only [Set.mem_ofPred_eq,radius] at hw ⊢
  unfold expected at y t
  linarith

end AtgCheck.Scored.Mixture
