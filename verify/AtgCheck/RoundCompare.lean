import AtgCheck.RoundDigits

/-! Exact comparisons for h = 2^b. The right and left versions
cover both positive and negative rational exponents. -/
namespace AtgCheck.Halving.Scale
open Filter Finset
open scoped Topology
variable {h j b n m u v l k a x y z c r S N C K L : ℕ}

lemma real_power (b j : ℕ) (d : ℕ) (hd : 0<d) :
    ((power b:ℝ)^((j:ℝ)/d))^d = (power (b*j):ℝ) := by
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),
    Real.rpow_natCast,← scaled,Nat.cast_pow]

theorem grow_iff {d : ℕ} (hd : 0<d) :
    (x:ℝ) ≤ (y:ℝ)*(power b:ℝ)^((j:ℝ)/d) ↔ x^d ≤ y^d*power (b*j) := by
  have q : 0 ≤ (y:ℝ)*(power b:ℝ)^((j:ℝ)/d) := by positivity
  constructor
  · intro t
    have e := pow_le_pow_left₀ (Nat.cast_nonneg _) t d
    rw [mul_pow,real_power b j d hd] at e
    exact_mod_cast e
  · intro t
    apply le_of_pow_le_pow_left₀ hd.ne' q
    rw [mul_pow,real_power b j d hd]
    exact_mod_cast t

theorem shrink_iff {d : ℕ} (hd : 0<d) :
    (x:ℝ) ≤ (y:ℝ)*(power b:ℝ)^(-((j:ℝ)/d)) ↔ x^d*power (b*j) ≤ y^d := by
  have q : 0 < (power b:ℝ) := by exact_mod_cast positive b
  rw [Real.rpow_neg q.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  constructor
  · intro t
    have e := pow_le_pow_left₀ (by positivity) t d
    rw [mul_pow,real_power b j d hd] at e
    exact_mod_cast e
  · intro t
    apply le_of_pow_le_pow_left₀ hd.ne' (Nat.cast_nonneg _)
    rw [mul_pow,real_power b j d hd]
    exact_mod_cast t

theorem height (b : ℕ) : level (power b) = b := Nat.log_pow (by decide) _

theorem poly_bound {p : ℕ} (size : b<power 192) (room : 192*p ≤ b/1000) :
    (level (power b)+1)^p ≤ power (unit (power b)) := by
  rw [unit,height]
  apply le_trans (Nat.pow_le_pow_left size p)
  rw [scaled]
  exact mono room

end AtgCheck.Halving.Scale
