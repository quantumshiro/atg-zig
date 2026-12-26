import AtgCheck.PoleEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A uniform threshold independent of the compression, field and wire directions. -/
noncomputable section
namespace AtgCheck.Poles
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology


theorem eventual {C : ℝ} (hc : 0 < C) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ B : ℕ, B ≤ n^2 →
      C * overhead B n < Real.sqrt n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lim := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by positivity : 0 < Real.log 2 / (4*C))
  apply eventually_atTop.1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually lim,eventually_ge_atTop 2] with n ln hn
  intro B hb
  have two : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by linarith
  have bn : (B:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hb
  have step : 1+(B:ℝ)/n ≤ 2*n := by
    have one : (B:ℝ)/n ≤ n := (div_le_iff₀ pn).mpr (by linarith)
    linarith
  have le := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) step
  rw [Real.logb_mul (by norm_num) pn.ne', Real.logb_self_eq_one (by norm_num)] at le
  have base := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) two
  rw [Real.logb_self_eq_one (by norm_num)] at base
  have up : overhead B n ≤ 3 * Real.logb 2 n := by unfold overhead; linarith
  change ‖Real.log (n:ℝ)‖ ≤ _ * ‖(n:ℝ)^(1/(2:ℝ))‖ at ln
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.log_nonneg (by linarith))] at ln
  have lt : C * (3 * Real.logb 2 n) < Real.sqrt n := by
    unfold Real.logb
    field_simp at ln ⊢
    nlinarith only [ln,mul_pos h2 (Real.sqrt_pos.mpr pn)]
  exact (mul_le_mul_of_nonneg_left up hc.le).trans_lt lt

end AtgCheck.Poles
