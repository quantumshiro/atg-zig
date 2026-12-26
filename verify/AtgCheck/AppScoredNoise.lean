import AtgCheck.AppScoredEuler
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Exponential

/-! Countably many independent unit exponentials.
The real Laplace transform is obtained by integration. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def noise := expMeasure 1
instance : IsProbabilityMeasure noise := isProbabilityMeasure_expMeasure zero_lt_one

lemma noise_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂noise = ∫ x in Set.Ioi (0:ℝ), f x * Real.exp (-x) := by
  change ∫ x, f x ∂volume.withDensity (exponentialPDF 1) = _
  have m : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  have h : ∀ᵐ x ∂volume, exponentialPDF 1 x < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul m h,← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases l : 0 ≤ x
  · simp [exponentialPDF_of_nonneg l,Set.indicator,l,mul_comm,Real.exp_nonneg]
  simp [exponentialPDF_of_neg (lt_of_not_ge l),Set.indicator,l]

lemma noise_mean : ∫ x, x ∂noise = 1 := by
  rw [noise_integral]
  simpa [Real.Gamma_two,show (2:ℝ)-1=1 by norm_num] using Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show (0:ℝ) < 2 by norm_num) (show (0:ℝ) < 1 by norm_num)

lemma noise_pos : ∀ᵐ x ∂noise, 0 < x := by
  rw [ae_iff,show {x : ℝ | ¬0 < x} = Set.Iic 0 by ext; simp]
  rw [← measureReal_eq_zero_iff,← cdf_eq_real]
  simp [noise,cdf_expMeasure_eq zero_lt_one]

theorem noise_laplace {a : ℝ} (h : 0 ≤ a) :
    ∫ x, Real.exp (-a*x) ∂noise = (1+a)⁻¹ := by
  rw [noise_integral]
  have g (x : ℝ) : Real.exp (-a*x) * Real.exp (-x) = Real.exp (-(1+a) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [g]
  rw [integral_exp_mul_Ioi (by linarith : -(1+a) < 0)]
  rw [mul_zero,Real.exp_zero,neg_div_neg_eq,one_div]

abbrev Ω := ℕ → ℝ
def iid : Measure Ω := Measure.infinitePi (fun _ => noise)

instance : IsProbabilityMeasure iid := by unfold iid; infer_instance

lemma marginal (j : ℕ) : iid.map (fun x => x j) = noise :=
  Measure.infinitePi_map_eval _ _

lemma iid_pos : ∀ᵐ x ∂iid, ∀ j, 0 < x j := by
  refine ae_all_iff.mpr fun j => ae_of_ae_map (f := fun x : Ω => x j) (measurable_pi_apply j).aemeasurable ?_
  rw [marginal]
  exact noise_pos

lemma coordinate (j : ℕ) {f : ℝ → ℝ} (m : Measurable f) :
    ∫ x, f (x j) ∂iid = ∫ y, f y ∂noise := by
  rw [← marginal j,integral_map (measurable_pi_apply j).aemeasurable m.aestronglyMeasurable]

lemma iid_mean (j : ℕ) : ∫ x, x j ∂iid = 1 :=
  (coordinate j measurable_id).trans noise_mean

lemma iid_independent : iIndepFun (fun j x => x j) iid :=
  iIndepFun_infinitePi (P := fun _ => noise) (X := fun _ y => y) (fun _ => measurable_id)

end AtgCheck.Scored.Mixture
