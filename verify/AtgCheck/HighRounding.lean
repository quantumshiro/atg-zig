import AtgCheck.HighAsymptotic

/-! Closed certificates use only integer powers, including for the
penalty with an arbitrary (not necessarily dyadic) denominator height. -/
noncomputable section
namespace AtgCheck.High
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter
open scoped Classical Pointwise


theorem demand_exact {d n b : ℕ} (hn : 0 < n)
    (lo : 2^(b*n) ≤ d) (hi : d < 2^((b+1)*n)) :
    ⌊Real.logb 2 (d:ℝ) / n⌋₊ = b := by
  have pos : 0 < d := (by positivity : 0 < (2:ℕ)^(b*n)).trans_le lo
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr pos
  have nn : 0 ≤ Real.logb 2 (d:ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ d from pos))
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [Nat.floor_eq_iff (div_nonneg nn hp.le),le_div_iff₀ hp,div_lt_iff₀ hp,
    Real.le_logb_iff_rpow_le (by norm_num) hd, Real.logb_lt_iff_lt_rpow (by norm_num) hd,
    ← Nat.cast_mul, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.cast_mul,
    Real.rpow_natCast,Real.rpow_natCast]
  exact_mod_cast And.intro lo hi

theorem selector_exact {D h n k : ℕ} (hn : 0 < n) (hk : k ≠ 0)
    (lo : 2^((k-1)*n) < 2+h) (hi : 2+h ≤ 2^(k*n)) :
    ⌈precisionCost (some D) h / n⌉₊ = k := by
  have pos : (0:ℝ) < 2+h := by positivity
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [Nat.ceil_eq_iff hk,lt_div_iff₀ hp,div_le_iff₀ hp,precisionCost,
    Real.lt_logb_iff_rpow_lt (by norm_num) pos, Real.logb_le_iff_le_rpow (by norm_num) pos,
    ← Nat.cast_mul, ← Nat.cast_mul,Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast And.intro lo hi

end AtgCheck.High
