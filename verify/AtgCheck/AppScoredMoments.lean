import AtgCheck.AppScoredMixture

/-! Second and inverse half moments for the corrected finite
sampler. The noise at index zero controls the square-root error. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


lemma mean_le_root {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (h : MemLp f 2 μ) :
    (∫ x, |f x| ∂μ) ≤ Real.sqrt (∫ x, (f x)^2 ∂μ) := by
  have t := variance_nonneg |f| μ
  rw [variance_eq_sub h.abs] at t
  simp only [Pi.pow_apply,Pi.abs_apply,sq_abs] at t
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp t)

lemma noise_second : (∫ x, x^2 ∂noise) = 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ)<3 by norm_num)
    (show (0:ℝ)<1 by norm_num)
  have t : Real.Gamma 3 = 2 := by
    rw [show (3:ℝ)=2+1 by norm_num,Real.Gamma_add_one (by norm_num : (2:ℝ) ≠ 0),Real.Gamma_two,mul_one]
  rw [noise_integral]
  simpa [t,show (3:ℝ)-1=2 by norm_num,Real.rpow_two] using h

lemma noise_half : (∫ x, (Real.sqrt x)⁻¹ ∂noise) = Real.sqrt Real.pi := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<1 by norm_num)
  rw [noise_integral]
  simp only [show (1:ℝ)/2-1 = -(1/2) by norm_num,one_div (1:ℝ),inv_one,one_mul,
    Real.one_rpow,Real.Gamma_one_half_eq] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [Real.sqrt_eq_rpow,Real.rpow_neg (show 0 ≤ x from hx.le)]

lemma coordinate_second (j : ℕ) : (∫ x, (x j)^2 ∂iid) = 2 :=
  (coordinate j (f := fun y => y^2) (by fun_prop)).trans noise_second

lemma coordinate_mem (j : ℕ) : MemLp (fun x => x j) 2 iid :=
  (memLp_two_iff_integrable_sq (measurable_pi_apply j).aestronglyMeasurable).mpr
    (Integrable.of_integral_ne_zero (by rw [coordinate_second]; norm_num))

lemma coordinate_var (j : ℕ) : variance (fun x => x j) iid = 1 := by
  rw [variance_eq_sub (coordinate_mem j)]
  simp only [Pi.pow_apply,coordinate_second,iid_mean]
  norm_num

lemma term_mem (j : ℕ) : MemLp (term j) 2 iid := by
  unfold term
  simpa only [div_eq_inv_mul] using (coordinate_mem j).const_mul (((j:ℝ) + 1)^2)⁻¹

lemma term_var (j : ℕ) : variance (term j) iid = 1 / ((j:ℝ) + 1)^4 := by
  have e : term j = fun x : Ω => (((j:ℝ)+1)^2)⁻¹ * x j :=
    funext fun _ => div_eq_inv_mul _ _
  rw [e,variance_const_mul,coordinate_var,mul_one,inv_pow,← pow_mul]
  simp

lemma term_independent : iIndepFun term iid :=
  iid_independent.comp (fun j y => y / ((j:ℝ)+1)^2) (by intros; fun_prop)

def early (x : Ω) := (Real.sqrt (x 0))⁻¹

lemma early_mean : (∫ x, early x ∂iid) = Real.sqrt Real.pi :=
  (coordinate 0 (f := fun y => (Real.sqrt y)⁻¹) (by fun_prop)).trans noise_half

lemma early_int : Integrable early iid :=
  Integrable.of_integral_ne_zero (by rw [early_mean]; positivity)

end AtgCheck.Scored.Mixture
