import AtgCheck.IslandCompiler

/-! Startup and common tables in (11.3). The number of copies is
chosen from the exponent of the public procedure alone. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

open StageDescent StageDescent.Series
variable {D K n s q : ℕ}

lemma tables (base : power J 0.9 n ≤ (s:ℝ)) (D : ℕ) :
    power J 0.6 n ≤ (s:ℝ)*hp D n := by
  have k : power J 0.6 n ≤ power J 0.9 n := power.mono (by norm_num)
  exact (k.trans base).trans (le_mul_of_one_le_right (by positivity) (hp_unit (by positivity)))

lemma double (big : 2≤n) : (2:ℝ) ≤ hp 0.5 n := by
  change 2 ≤ (2:ℝ)^((0.5:ℝ)*n)
  apply Real.self_le_rpow_of_one_le (by norm_num)
  have l : (2:ℝ) ≤ n := by exact_mod_cast big
  linarith

theorem startup (big : 2≤n) (extra : D+2≤K) (base : power J 0.9 n ≤ (s:ℝ))
    (work : (q:ℝ) ≤ (s:ℝ)*hp D n + power J 0.6 n) :
    h n*q ≤ ⌊((s*H K n:ℕ):ℝ)*hp (-0.04) n⌋₊ := by
  have a : (q:ℝ) ≤ (s:ℝ)*hp D n*hp 0.5 n := by
    have pos := mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (hp_pos (a:=(D:ℝ)) (n:=n)).le
    linarith only [work,tables base D,mul_le_mul_of_nonneg_left (double big) pos]
  have b : (D:ℝ)+0.5+1 ≤ K+(-0.04:ℝ) := by
    have j : (D:ℝ)+2≤K := by exact_mod_cast extra
    linarith
  have step : hp D n * hp 0.5 n * h n ≤ hp K n * hp (-0.04) n := by
    have u : (h n:ℝ) = hp 1 n := by rw [hp_real,Real.rpow_one]
    rw [u,←hp_add,←hp_add,←hp_add]
    exact power.mono b
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_mul,←hp_nat]
  linarith only [mul_le_mul_of_nonneg_left step (Nat.cast_nonneg (α:=ℝ) s),
    mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (h n))]

end AtgCheck.Islands
