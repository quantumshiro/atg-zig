import AtgCheck.AppScoredBlocks

/-! Concentration for any Lipschitz integrand of the logistic
vector. Taking a common antithetic pair does not increase the
Lipschitz constant. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


variable {c : ℝ} {f : E → ℝ}

def Control (c : ℝ) (f : E → ℝ) : Prop := ∀ z w : E, |f z - f w| ≤ c * ‖z-w‖

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Control.continuous (g : Control c f) : Continuous f := by
  apply LipschitzWith.continuous (K := Real.toNNReal c)
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [Real.dist_eq,dist_eq_norm]
  exact (g z w).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Control.integrable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {v : X → E} (g : Control c f) (h : Integrable v μ) : Integrable (fun x => f (v x)) μ := by
  refine ((h.norm.const_mul c).add (integrable_const ‖f 0‖)).mono'
    (g.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have l := g (v x) 0
  rw [sub_zero] at l
  simp only [Real.norm_eq_abs,Pi.add_apply]
  simpa only [sub_zero] using (abs_sub_le (f (v x)) (f 0) 0).trans (add_le_add_left l _)

def opposite (f : E → ℝ) (z : E) := (f z + f (-z)) / 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Control.opposite (g : Control c f) : Control c (Mixture.opposite f) := by
  intro z w
  obtain ⟨a,b⟩ := abs_le.mp (g z w)
  have h := g (-z) (-w)
  rw [neg_sub_neg,norm_sub_rev] at h
  obtain ⟨u,v⟩ := abs_le.mp h
  unfold Mixture.opposite
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma Control.opposite_integral (g : Control c f) :
    (∫ w, Mixture.opposite f (draw w) ∂joint E) = ∫ z, f z ∂vectorLaw E := by
  have p : Integrable (Mixture.opposite f) (vectorLaw E) := g.opposite.integrable vector_moment
  rw [← integral_map draw_meas.aemeasurable p.aestronglyMeasurable]
  change (∫ z, Mixture.opposite f z ∂vectorLaw E) = _
  have q : Integrable f (vectorLaw E) := g.integrable vector_moment
  have u : Integrable (fun z => f (-z)) (vectorLaw E) := g.integrable (vector_moment (E := E)).neg
  let neg := LinearIsometryEquiv.neg ℝ (E := E)
  have inv : (vectorLaw E).map neg = vectorLaw E := logistic_vector.invariant neg
  have e : (∫ z, f (-z) ∂vectorLaw E) = ∫ z, f z ∂vectorLaw E := by
    have j : AEStronglyMeasurable f ((vectorLaw E).map neg) :=
      inv.symm ▸ q.aestronglyMeasurable
    exact (integral_map neg.continuous.measurable.aemeasurable j).symm.trans (by rw [inv])
  simp only [Mixture.opposite,integral_div]
  rw [integral_add q u,e]
  ring

def evaluate (f : E → ℝ) (m : ℕ) (w : Ω × E) := f (sample m w)

theorem Control.bias {m : ℕ} (g : Control c f) (hc : 0 ≤ c) (hm : 0 < m) :
    |(∫ w, evaluate (Mixture.opposite f) m w ∂joint E) - ∫ z, f z ∂vectorLaw E| ≤
      c * distanceBound (Module.finrank ℝ E) m := by
  rw [← g.opposite_integral,abs_sub_comm,← integral_sub (g.opposite.integrable draw_int)
    (show Integrable (evaluate (Mixture.opposite f) m) (joint E) from
      g.opposite.integrable (sample_int m)),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have d := ((draw_int (E := E)).sub (sample_int m)).norm
  have u := g.opposite.integrable (sample_int m)
  refine le_trans (integral_mono ((g.opposite.integrable draw_int).sub u).norm
    (d.const_mul c) ?_) ?_
  · intro w
    exact g.opposite (draw w) (sample m w)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (displacement hm) hc

end AtgCheck.Scored.Mixture
