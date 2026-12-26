import AtgCheck.AppScoredBits
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! A direct characteristic-function calculation. The logit of a
uniform variate has logistic tails. Its Fourier integral on (0,1)
is already in beta form. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def quantile (x : ℝ) := Real.log x - Real.log (1 - x)
def logistic := (volume.restrict (Set.Ioo (0:ℝ) 1)).map quantile

@[fun_prop] lemma measurable_quantile : Measurable quantile := by unfold quantile; fun_prop

instance : IsProbabilityMeasure logistic := by
  constructor
  simp [logistic,Measure.map_apply measurable_quantile MeasurableSet.univ,Real.volume_Ioo]

lemma quantile_tail (t : ℝ) :
    logistic (Set.Ioi t) = ENNReal.ofReal ((1 + Real.exp t)⁻¹) := by
  have g (x : ℝ) (a : 0 < x) (b : x < 1) :
      t < quantile x ↔ Real.exp t / (1 + Real.exp t) < x := by
    have d := sub_pos.mpr b
    rw [quantile,← Real.exp_lt_exp,Real.exp_sub,Real.exp_log a,Real.exp_log d,
      lt_div_iff₀ d,div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have e : quantile ⁻¹' Set.Ioi t ∩ Set.Ioo 0 1 =
      Set.Ioo (Real.exp t / (1 + Real.exp t)) 1 := by
    ext x
    refine ⟨fun ⟨h,a,b⟩ => ⟨(g x a b).mp h,b⟩,fun ⟨h,b⟩ => ?_⟩
    have a : 0 < x := lt_trans (by positivity) h
    exact ⟨(g x a b).mpr h,a,b⟩
  rw [logistic,Measure.map_apply measurable_quantile measurableSet_Ioi,
    Measure.restrict_apply (measurable_quantile measurableSet_Ioi),e,Real.volume_Ioo]
  congr 1
  field_simp
  ring

open Complex in
lemma quantile_exp (u : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    exp (↑u * ↑(quantile x) * I) =
      (x:ℂ) ^ (1 + ↑u * I - 1) * (1 - (x:ℂ)) ^ (1 - ↑u * I - 1) := by
  have d := sub_pos.mpr hx.2
  have e : 1 - (x:ℂ) = ↑(1-x) := by push_cast; rfl
  rw [e,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.1.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr d.ne'),← exp_add,quantile,ofReal_sub,
    ofReal_log hx.1.le,ofReal_log d.le]
  congr 1
  ring

open Complex in
theorem char_beta (u : ℝ) :
    charFun logistic u = Gamma (1 + u*I) * Gamma (1 - u*I) := by
  have h : charFun logistic u = betaIntegral (1 + u*I) (1 - u*I) := by
    rw [charFun_apply_real,logistic,integral_map measurable_quantile.aemeasurable (by fun_prop),
      betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ h => quantile_exp _ h
  rw [h,betaIntegral_eq_Gamma_mul_div _ _ (by simp) (by simp),
    show 1 + (u:ℂ)*I + (1 - (u:ℂ)*I) = 1+1 by ring,Gamma_add_one _ one_ne_zero,Gamma_one]
  simp

def ratio (u : ℝ) := if u = 0 then 1 else Real.pi * u / Real.sinh (Real.pi * u)

open Complex in
theorem char_logistic (u : ℝ) : charFun logistic u = ↑(ratio u) := by
  by_cases h : u = 0
  · simp [h,ratio]
  have z : (u:ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr h) I_ne_zero
  rw [char_beta,add_comm,Gamma_add_one _ z,mul_assoc,Gamma_mul_Gamma_one_sub,
      ← mul_assoc (Real.pi:ℂ),sin_mul_I,ratio,if_neg h,ofReal_div,ofReal_sinh,ofReal_mul,
      ← mul_div_assoc]
  rw [mul_comm _ (Real.pi:ℂ),← mul_assoc,mul_div_mul_right _ _ I_ne_zero]

end AtgCheck.Scored.Mixture
