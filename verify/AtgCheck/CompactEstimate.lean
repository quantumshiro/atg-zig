import AtgCheck.CompactCount

/-! Bounds for a greedy bank and a six-edge peeling bank. M is one
sixteenth of the number of available outputs, rounded down. -/
noncomputable section
namespace AtgCheck.Compact
open scoped Classical
open Finset
variable {n m d c M t a b : ℕ}

def threshold (c M : ℕ) := M/(128*c)
def degree (c : ℕ) := 8*((c+11)*(128*c))

lemma binomial (n t : ℕ) (ht : 0 < t) :
    (n.choose t:ℝ) ≤ (3*n/t)^t := by
  have ht' : 0 < (t:ℝ) := by positivity
  have small := Real.pow_div_factorial_le_exp (t:ℝ) ht'.le t
  have ex : Real.exp (t:ℝ) ≤ (3:ℝ)^t := by
    rw [← mul_one (t:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  apply (Nat.choose_le_pow_div t n).trans
  rw [div_pow,mul_pow,le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,mul_comm (_^t : ℝ) _,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (small.trans ex) (by positivity)

lemma greedy_bound (hc : 0 < c) (hm : 0 < M) (hn : n ≤ c*M) :
    budget n (10*M) (degree c) (threshold c M + 1) (9*M) < 1 := by
  have guard : M < 128*c*(threshold c M+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have gap : n+10*M < (c+11)*(128*c)*(threshold c M+1) := by
    rw [mul_assoc]
    have le := Nat.mul_lt_mul_of_pos_left guard (show 0<c+11 by omega)
    rw [add_mul] at le
    omega
  have small : (9/10:ℝ)^8 ≤ 2⁻¹ := by norm_num
  have prob : (9/10:ℝ)^(degree c*(threshold c M+1)) ≤ (2:ℝ)⁻¹^(n+10*M+1) := by
    rw [degree,mul_assoc,pow_mul]
    refine (pow_le_pow_left₀ (by positivity) small _).trans ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) gap
  have rat : ((9*M:ℕ):ℝ)/(10*M:ℕ) = 9/10 := by
    push_cast
    field_simp
  have left : (n.choose (threshold c M+1):ℝ) ≤ 2^n := by exact_mod_cast Nat.choose_le_two_pow _ _
  have right : ((10*M).choose (9*M):ℝ) ≤ 2^(10*M) := by exact_mod_cast Nat.choose_le_two_pow _ _
  unfold budget
  rw [rat]
  apply lt_of_le_of_lt (mul_le_mul
    (mul_le_mul left right (by positivity) (by positivity)) prob (by positivity) (by positivity))
  rw [← pow_add,inv_pow,pow_succ,← div_eq_mul_inv,div_lt_one (by positivity)]
  exact lt_mul_of_one_lt_right (by positivity) (by norm_num)

lemma peeling_bound (hc : 0 < c) (hm : 0 < M) (hn : n ≤ c*M)
    (lo : 0 < t) (hi : t ≤ threshold c M) :
    budget n (2*M) 6 t (3*t) ≤ (1/2:ℝ)^t := by
  have h : t*(128*c) ≤ M := (Nat.le_div_iff_mul_le (by positivity)).mp hi
  have mass : (n:ℝ) ≤ c*M := by exact_mod_cast hn
  have size : (t:ℝ)*(128*c) ≤ M := by exact_mod_cast h
  have one : (1:ℝ) ≤ c := by exact_mod_cast hc
  have bound : (3*n/(t:ℝ)) * (3*(2*M:ℝ)/(3*t))^3 * (3*t/(2*M:ℝ))^6 ≤ 1/2 := by
    have k := pow_le_pow_left₀ (by positivity) size 2
    have lt := mul_le_mul_of_nonneg_left k (show 0 ≤ (M:ℝ) by positivity)
    have d := mul_le_mul_of_nonneg_right mass (sq_nonneg (t:ℝ))
    have e := mul_le_mul_of_nonneg_right one (show 0 ≤ (M:ℝ)*t^2*c by positivity)
    field_simp
    nlinarith only [lt,d,e,show 0 ≤ (M:ℝ)^3 by positivity]
  unfold budget
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (binomial n t lo)
    (binomial (2*M) (3*t) (by omega)) (by positivity) (by positivity)) (by positivity)).trans
  push_cast
  rw [pow_mul _ 3,pow_mul _ 6,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) bound _

end AtgCheck.Compact
