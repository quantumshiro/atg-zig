import AtgCheck.RoundScale

/-! Passing from integer powers to the fractional exponents in the
paper. We only use positive values of h. -/
noncomputable section
namespace AtgCheck.Halving.Scale
open Filter Finset
open scoped Topology
variable {h j b n m u v l k a x y z c r S N C K L : ℕ}

def scale (h j : ℕ) : ℝ := (h:ℝ)^((j:ℝ)/1000)

theorem weight (hh : h≠0) (j) :
    (lower h j:ℝ) ≤ scale h j ∧ scale h j ≤ upper h j := by
  have p : (scale h j)^1000 = (h:ℝ)^j := by
    rw [scale,← Real.rpow_mul_natCast (by positivity)]
    rw [show (j:ℝ)/1000 * (↑(1000:ℕ):ℝ) = j by push_cast; ring,Real.rpow_natCast]
  have e : 0≤scale h j := by unfold scale; positivity
  obtain ⟨l,u⟩ := roots hh j
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 1000≠0) e
    rw [p]
    exact_mod_cast l
  · apply le_of_pow_le_pow_left₀ (by decide : 1000≠0) (Nat.cast_nonneg _)
    rw [p]
    exact_mod_cast u

theorem bound (hh : h≠0) (b : C*upper h j ≤ S) :
    (C:ℝ) ≤ (S:ℝ)*(h:ℝ)^(-((j:ℝ)/1000)) := by
  have hp : 0 < scale h j := by unfold scale; positivity
  unfold scale at hp
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left (weight hh j).2 (Nat.cast_nonneg _)).trans
    (by exact_mod_cast b)

theorem local_log (p : ℕ) : ∀ᶠ h in atTop, (level h+1)^p ≤ power (unit h) := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt p (by norm_num : 1<(2:ℝ))
  have s := (t.const_mul ((2000:ℝ)^p)).eventually
    (gt_mem_nhds (show (2000:ℝ)^p*0<1 by norm_num))
  filter_upwards [large.eventually s,large.eventually (eventually_ge_atTop 1)] with h hx hy
  change 2000^p*((unit h:ℝ)^p/2^unit h)<1 at hx
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,← mul_pow] at hx
  have q : (2000*unit h)^p ≤ power (unit h) := by unfold power; exact_mod_cast hx.le
  apply le_trans _ q
  apply Nat.pow_le_pow_left
  unfold unit at hy ⊢
  omega

end AtgCheck.Halving.Scale
