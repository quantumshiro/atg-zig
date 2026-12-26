import AtgCheck.AppScoredTransform
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Explicit dimension-free construction of the logistic vector,
including the zero-dimensional space. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def radial (x : Ω) := Real.sqrt (2 * series x)

@[fun_prop] lemma radial_meas : Measurable radial := (series_meas.const_mul 2).sqrt

lemma radial_int : Integrable radial iid := by
  refine ((integrable_const (1:ℝ)).add series_int).mono' radial_meas.aestronglyMeasurable ?_
  filter_upwards [series_nonneg] with x hx
  have t := Real.sq_sqrt (by positivity : 0 ≤ 2 * series x)
  simp only [Pi.add_apply,radial,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [sq_nonneg (series x),Real.sqrt_nonneg (2 * series x)]

def draw (w : Ω × E) := radial w.1 • w.2

@[fun_prop] lemma draw_meas : Measurable (draw (E := E)) :=
  (radial_meas.comp measurable_fst).smul measurable_snd

def vectorLaw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :=
  (iid.prod (stdGaussian E)).map draw

instance : IsProbabilityMeasure (vectorLaw E) :=
  Measure.isProbabilityMeasure_map draw_meas.aemeasurable

lemma vector_moment : Integrable (fun z => z) (vectorLaw E) := by
  rw [vectorLaw,integrable_map_measure (by fun_prop) draw_meas.aemeasurable]
  exact radial_int.smul_prod IsGaussian.integrable_id

open Complex in
lemma gaussian_step (t : E) (x : Ω) (hx : 0 ≤ series x) :
    (∫ g, exp (↑⟪draw (x,g),t⟫ * I) ∂stdGaussian E) = ↑(Real.exp (-(‖t‖^2) * series x)) := by
  have eq (g : E) : ⟪draw (x,g),t⟫ = ⟪g,radial x • t⟫ := by
    simp [draw,real_inner_smul_left,real_inner_smul_right]
  simp_rw [eq]
  rw [← charFun_apply,charFun_stdGaussian,norm_smul,Real.norm_of_nonneg
    (show 0 ≤ radial x from Real.sqrt_nonneg _),ofReal_exp]
  have h : (radial x)^2 = 2 * series x := Real.sq_sqrt (by positivity)
  rw [← ofReal_pow,← ofReal_neg,mul_pow,h]
  push_cast
  congr 1
  ring

open Complex in
theorem vector_char (t : E) : charFun (vectorLaw E) t = ↑(ratio ‖t‖) := by
  have h : Integrable (fun w : Ω × E => exp (↑⟪draw w,t⟫ * I)) (iid.prod (stdGaussian E)) := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
    exact Eventually.of_forall fun _ => (norm_exp_ofReal_mul_I _).le
  rw [charFun_apply,vectorLaw,integral_map draw_meas.aemeasurable (by fun_prop),
    integral_prod _ h,← transform,← integral_complex_ofReal]
  exact integral_congr_ae (series_nonneg.mono fun x hx => gaussian_step t x hx)

lemma ratio_abs (u : ℝ) : ratio |u| = ratio u := by
  rcases le_total 0 u with a|a
  · rw [abs_of_nonneg a]
  simp [abs_of_nonpos a,ratio,Real.sinh_neg]

theorem projection (x : E) (hx : ‖x‖ = 1) :
    (vectorLaw E).map (fun z => ⟪z,x⟫) = logistic := by
  apply Measure.ext_of_charFun
  funext u
  rw [char_projection,vector_char,char_logistic,norm_smul,hx,mul_one,Real.norm_eq_abs,ratio_abs]

theorem logistic_vector : Logistic (vectorLaw E) := by
  refine ⟨inferInstance,vector_moment,fun x hx z => ?_⟩
  have h := congrArg (fun μ : Measure ℝ => μ (Set.Ioi z)) (projection x hx)
  simp only [Measure.map_apply (show Measurable (fun w : E => ⟪w,x⟫) by fun_prop)
    measurableSet_Ioi,quantile_tail] at h
  rw [measureReal_def]
  exact (congrArg ENNReal.toReal h).trans (ENNReal.toReal_ofReal (by positivity))

end AtgCheck.Scored.Mixture
