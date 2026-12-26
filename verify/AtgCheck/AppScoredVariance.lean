import AtgCheck.AppScoredSampler

/-! A finite-sample variance bound independent of the scores.
The corrected squared radius has the same mean as the full one. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
variable {K I R : Type} [Field K] [Fintype I] [Fintype R] {v : Columns K I R} (hv : spans v)
  (b : I → Pos E) {ρ : ℝ}


lemma approx_energy (m : ℕ) : (∫ x, (approx m x)^2 ∂iid) = Real.pi^2 / 3 := by
  have h : (fun x => (approx m x)^2) =ᵐ[iid] fun x => 2 * (partialSum m x + correction m) := by
    filter_upwards [positive] with x hx
    exact Real.sq_sqrt (mul_nonneg zero_le_two
      (add_nonneg (sum_nonneg (fun i _ => hx i)) (correction_nonneg m)))
  have a : Integrable (partialSum m) iid := integrable_finsetSum _ fun j _ => term_int j
  rw [integral_congr_ae h,integral_const_mul,integral_add a (integrable_const _)]
  simp only [partialSum,integral_finsetSum _ (fun j _ => term_int j),term_mean,correction,
    integral_const,probReal_univ,one_smul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma sample_energy_eq (m : ℕ) (w : Ω × E) :
    ‖sample m w‖^2 = (approx m w.1)^2 * ‖w.2‖^2 := by
  rw [sample,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

lemma sample_energy (m : ℕ) :
    (∫ w, ‖sample m w‖^2 ∂joint E) = Real.pi^2 / 3 * (Module.finrank ℝ E:ℝ) := by
  simp_rw [sample_energy_eq]
  rw [joint,integral_prod_mul (fun x => (approx m x)^2) (fun g : E => ‖g‖^2),
    approx_energy,gaussian_energy]

lemma sample_mem (m : ℕ) : MemLp (sample m) 2 (joint E) := by
  rw [memLp_two_iff_integrable_sq_norm (sample_int m).aestronglyMeasurable]
  have r : Integrable (fun x => (approx m x)^2) iid :=
    Integrable.of_integral_ne_zero (by rw [approx_energy]; positivity)
  have g : Integrable (fun x => ‖x‖^2) (stdGaussian E) :=
    (memLp_two_iff_integrable_sq_norm (f := id) aestronglyMeasurable_id).mp IsGaussian.memLp_two_id
  simp only [sample_energy_eq]
  exact r.mul_prod g

def varianceBound (rank d : ℕ) (ρ : ℝ) := (rank * ρ)^2 * (Real.pi^2 / 3 * (d:ℝ))

theorem trial_variance (m : ℕ) (a : E) (h : ∀ i, dist (b i).1 a ≤ ρ) :
    MemLp (trial hv b a m) 2 (joint E) ∧
    variance (trial hv b a m) (joint E) ≤ varianceBound (Fintype.card R) (Module.finrank ℝ E) ρ := by
  let c := paired hv b a 0
  let f (w) := trial hv b a m w - c
  let u (w : Ω × E) := Fintype.card R * ρ * ‖sample m w‖
  have g : MemLp u 2 (joint E) := (sample_mem m).norm.const_mul _
  have l (w : Ω × E) : |f w| ≤ u w := by
    simpa only [f,c,u,trial,sub_zero] using paired_dist hv b a h (sample m w) 0
  have hf : Integrable f (joint E) := (trial_int hv b a m).sub (integrable_const _)
  have t := g.mono hf.aestronglyMeasurable (Eventually.of_forall fun w => by
    simpa only [Real.norm_eq_abs] using (l w).trans (le_abs_self _))
  refine ⟨?_,?_⟩
  · have e : trial hv b a m = f + (fun _ => c) := funext fun _ => (sub_add_cancel _ _).symm
    rw [e]
    exact t.add (memLp_const _)
  rw [← variance_sub_const (trial_int hv b a m).aestronglyMeasurable c]
  refine (variance_le_expectation_sq hf.aestronglyMeasurable).trans ?_
  have d : (∫ w, (f w)^2 ∂joint E) ≤ ∫ w, (u w)^2 ∂joint E :=
    integral_mono ((memLp_two_iff_integrable_sq t.aestronglyMeasurable).mp t)
      ((memLp_two_iff_integrable_sq g.aestronglyMeasurable).mp g)
      (fun w => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (l w) 2)
  refine d.trans_eq ?_
  simp only [u,mul_pow]
  rw [integral_const_mul,sample_energy]
  rw [varianceBound,mul_pow]

end AtgCheck.Scored.Mixture
