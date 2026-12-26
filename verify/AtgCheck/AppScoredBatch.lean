import AtgCheck.AppScoredVariance

/-! Chebyshev's inequality for the average over independent
antithetic pairs. The number of trials counts pairs, not signs. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → ℝ} {p : ℕ}

abbrev batch (μ : Measure X) [IsProbabilityMeasure μ] (p : ℕ) :=
  Measure.pi (fun _ : Fin p => μ)

def average (f : X → ℝ) (w : Fin p → X) := (p:ℝ)⁻¹ * ∑ i, f (w i)

lemma single_map (μ : Measure X) [IsProbabilityMeasure μ] (i : Fin p) :
    (batch μ p).map (Function.eval i) = μ := by
  simp [batch,Measure.pi_map_eval]

lemma eval_mem (h : MemLp f 2 μ) (i : Fin p) :
    MemLp (f ∘ Function.eval i) 2 (batch μ p) :=
  h.comp_measurePreserving ⟨measurable_pi_apply _,single_map μ i⟩

lemma avg_mem (h : MemLp f 2 μ) (p : ℕ) :
    MemLp (average f) 2 (batch μ p) :=
  (memLp_finsetSum univ (f := fun i => f ∘ Function.eval i)
    (fun i _ => eval_mem h i)).const_mul _

lemma avg_mean (h : MemLp f 2 μ) (hp : 0 < p) :
    (∫ w, average f w ∂batch μ p) = ∫ x, f x ∂μ := by
  have e (i : Fin p) : (∫ w, f (w i) ∂batch μ p) = ∫ x, f x ∂μ := by
    have g : AEStronglyMeasurable f ((batch μ p).map (Function.eval i)) := by
      rw [single_map]; exact h.aestronglyMeasurable
    rw [← integral_map (measurable_pi_apply i).aemeasurable g,single_map]
  unfold average
  rw [integral_const_mul,integral_finsetSum univ (f := fun (i : Fin p) (w : Fin p → X) => f (w i))
    (fun i _ => (eval_mem h i).integrable (by norm_num))]
  simp [e,hp.ne']

lemma avg_variance (h : MemLp f 2 μ) (hp : 0 < p) :
    variance (average f) (batch μ p) = variance f μ / p := by
  let F (i : Fin p) : (Fin p → X) → ℝ := f ∘ Function.eval i
  have ind : iIndepFun F (batch μ p) :=
    iIndepFun_pi (μ := fun _ : Fin p => μ) (X := fun _ => f) (fun _ => h.aemeasurable)
  have e (i) : variance (F i) (batch μ p) = variance f μ := by
    have g : AEMeasurable f ((batch μ p).map (Function.eval i)) := by
      rw [single_map]; exact h.aemeasurable
    unfold F
    rw [← variance_map g (measurable_pi_apply _).aemeasurable,single_map]
  have eq : average f = (fun w => (p:ℝ)⁻¹ * (∑ i, F i) w) := by
    funext w
    rw [average,Finset.sum_apply]
    rfl
  rw [eq,variance_const_mul,IndepFun.variance_sum (X := F) (fun i _ => eval_mem h i)
    (fun _ _ _ _ d => ind.indepFun d)]
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem avg_chebyshev (h : MemLp f 2 μ) (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    batch μ p {w | t ≤ |average f w - ∫ x, f x ∂μ|} ≤ ENNReal.ofReal (variance f μ / p / t^2) := by
  have g := meas_ge_le_variance_div_sq (avg_mem h p) ht
  rw [avg_mean h hp,avg_variance h hp] at g
  exact g

end AtgCheck.Scored.Mixture
