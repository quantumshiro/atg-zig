import AtgCheck.AppScoredLogit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Euler's sine product at an imaginary argument. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def factors (u : ℝ) (n : ℕ) :=
  ∏ j ∈ range n, (1 + u^2 / ((j:ℝ)+1)^2)

open Complex in
lemma euler (u : ℝ) :
    Tendsto (fun n => Real.pi * u * factors u n) atTop (𝓝 (Real.sinh (Real.pi * u))) := by
  have h := tendsto_euler_sin_prod ((u:ℂ) * I)
  rw [← mul_assoc,sin_mul_I,← ofReal_mul,← ofReal_sinh] at h
  have f (n : ℕ) :
      (↑(factors u n) : ℂ) =
        ∏ j ∈ range n, ((1:ℂ) - (u * I) ^ 2 / (↑j + 1) ^ 2) := by
    simp [factors,mul_pow,I_sq,neg_div]
  have g := h.div_const I
  simp only [← f,mul_right_comm _ I,mul_div_cancel_right₀ _ I_ne_zero] at g
  simpa only [Function.comp_def,← ofReal_mul,ofReal_re] using (continuous_re.tendsto _).comp g

theorem product_limit (u : ℝ) :
    Tendsto (fun n => (factors u n)⁻¹) atTop (𝓝 (ratio u)) := by
  by_cases h : u = 0
  · simp [h,factors,ratio]
  have c : Real.pi * u ≠ 0 := mul_ne_zero Real.pi_ne_zero h
  have d : Real.sinh (Real.pi * u) ≠ 0 := by
    simpa using Real.sinh_strictMono.injective.ne c
  have g := (tendsto_const_nhds (x := Real.pi*u)).div (euler u) d
  simp only [ratio,if_neg h]
  refine g.congr (fun n => ?_)
  simp only [Pi.div_apply]
  rw [← div_div,div_self c,one_div]

end AtgCheck.Scored.Mixture
