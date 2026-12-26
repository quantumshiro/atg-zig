import AtgCheck.StageDescentSize

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

open AtgCheck.Transfer.Growth
namespace Series

/-! Compare 2^{o(h)} with the rail and pin counts. The rail count
satisfies e/128 ≤ E ≤ e. All constants used below are fixed before n. -/

variable {f : ℕ → ℝ} {A n w b : ℕ} {a κ : ℝ}

theorem negligible (hf : Slow J f) (A : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ E : ℕ, e A n ≤ 128*E → f n ≤ d*E := by
  filter_upwards [((hf.ratio (by norm_num : (0:ℝ)<1)).eventually_le_const
    (show 0 < d/128 by positivity)), e_lower A] with n hn he
  intro E hE
  rw [←Vreal] at hn
  have hV : (V n:ℝ) ≤ 128 * E := by exact_mod_cast he.trans hE
  exact ((div_le_iff₀ (Nat.cast_pos.mpr Vpos)).mp hn).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left hV hd.le])

lemma upper (hf : Slow J f) (A : ℕ) :
    ∀ᶠ n in atTop, f n * e A n ≤ (V n:ℝ)^2 := by
  filter_upwards [(hf.mul Tslow).bound (by norm_num : (0:ℝ) < 1)] with n hn
  rw [←Vreal] at hn
  by_cases h : 0 ≤ f n
  · have eq : (e A n:ℝ) ≤ T n * (V n:ℝ) := by exact_mod_cast e_upper A n
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left eq h).trans (by
      rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hn (by positivity))
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)).trans (sq_nonneg _)

theorem denominator (hf : Slow J f) (A : ℕ) :
    ∀ᶠ n in atTop, ∀ E : ℕ, e A n ≤ 128*E → f n * e A n + 100*E ≤ (E:ℝ)^2 := by
  filter_upwards [negligible (((Slow.const J 128).mul hf).add (Slow.const J 100))
    A (d:=1) zero_lt_one, negligible (Slow.const J 100) A (d:=1) zero_lt_one] with n hn hh
  intro E hE
  by_cases h : 0 ≤ f n
  · have a : (e A n:ℝ) ≤ 128 * E := by exact_mod_cast hE
    have b := mul_le_mul_of_nonneg_left a h
    have c := mul_le_mul_of_nonneg_right (hn E hE) (Nat.cast_nonneg E)
    nlinarith only [b,c]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h)
    (Nat.cast_nonneg (e A n)),mul_le_mul_of_nonneg_right (hh E hE) (Nat.cast_nonneg E)]

theorem admissible (A b : ℕ) (ha : 0 ≤ a) (hk : 0 ≤ κ) (hw : 13 ≤ κ*w) :
    ∀ᶠ n in atTop, ∀ (r : Ready A w b n) (Y : ℝ), 0 ≤ Y → Y ≤ e A n * hp A n →
      ∀ i ≤ r.schedule.J, ∀ U, budget A a κ n Y i ≤ U → U ≤ 2*budget A a κ n Y i →
        (V n:ℝ)^(0.9:ℝ) ≤ U ∧ U ≤ (V n:ℝ)^2 := by
  filter_upwards [e_lower A, upper ((Slow.const J 65536).mul (hp_slow (A+3*κ))) A] with n he hl
  intro r Y hy cap i hi U hU hU'
  constructor
  · have l : V n ≤ U := he.trans ((start_low hk hy).trans ((volume.lower ..).trans hU))
    have p : (1:ℝ) ≤ V n := by exact_mod_cast Vpos (n:=n)
    exact (Real.rpow_le_rpow_of_exponent_le p
      (show (0.9:ℝ) ≤ 1 by norm_num)).trans (by rw [Real.rpow_one]; exact_mod_cast l)
  have p := polynomial r ha hk hw hy cap hi
  have q : (U:ℝ) ≤ 2 * (budget A a κ n Y i:ℝ) := by exact_mod_cast hU'
  nlinarith only [p,q,hl]

theorem path_room (A : ℕ) : ∀ᶠ n in atTop, ∀ E ≤ e A n,
    100*E + (V n)^3 ≤ (V n)^4 := by
  filter_upwards [upper (Slow.const J 100) A] with n h
  intro E he
  have k : 2 ≤ V n := by
    exact (le_trans (by decide : 2 ≤ 2^1)
      (Nat.pow_le_pow_right (by decide) (hpos (n:=n))))
  have u := (Nat.mul_le_mul_left 100 he).trans
    ((show 100*e A n ≤ (V n)^2 by exact_mod_cast h).trans
      (Nat.pow_le_pow_right Vpos (by decide : 2 ≤ 3)))
  rw [pow_succ (V n) 3]
  nlinarith only [u,Nat.mul_le_mul_left (V n^3) k]

end Series
end AtgCheck.StageDescent
