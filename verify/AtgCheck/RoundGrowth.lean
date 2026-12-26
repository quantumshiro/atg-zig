import AtgCheck.RoundReal

/-! Fix a growth factor at most 2^L per round. The resulting rate
is uniform in the precision, the reference load and the table scale. -/
noncomputable section
namespace AtgCheck.Halving.Scale
open Filter Finset
open scoped Topology
variable {h j b n m u v l k a x y z c r S N C K L : ℕ}

def span (L : ℕ) := 2000*(L+1)
def rate (L : ℕ) := 1/(span L:ℝ)
def rounds (h L : ℕ) := level h / span L

lemma span_pos (L) : 0 < span L := by unfold span; omega

theorem strict (L : ℕ) : 0<rate L ∧ rate L < (1:ℝ)/1000 := by
  have h : 1000 < (span L:ℝ) := by
    exact_mod_cast (show 1000 < span L by unfold span; omega)
  unfold rate
  exact ⟨by positivity,one_div_lt_one_div_of_lt (by norm_num) h⟩

theorem rate_limit (b : (N:ℝ)≤rate L * Real.logb 2 h) : N≤rounds h L := by
  have p : 0 < (span L:ℝ) := by exact_mod_cast span_pos L
  rw [rounds,Nat.le_div_iff_mul_le (span_pos L),level,← Real.natFloor_logb_natCast]
  apply Nat.le_floor
  rw [rate,one_div,inv_mul_eq_div,le_div_iff₀ p] at b
  push_cast
  norm_num at *
  exact b

theorem round_limit (b : N≤rounds h L) : 2*(N*L+N) ≤ unit h := by
  rw [rounds,Nat.le_div_iff_mul_le (span_pos L),span] at b
  rw [unit,Nat.le_div_iff_mul_le (by decide : 0<1000)]
  linarith

theorem enough (L N : ℕ) : ∀ᶠ h in atTop, N≤rounds h L := by
  filter_upwards [large.eventually (eventually_ge_atTop (N*span L))] with h e
  rw [rounds,Nat.le_div_iff_mul_le (span_pos L)]
  exact e.trans (Nat.div_le_self _ _)

theorem growth (b : N≤rounds h L) (fix : 2*c≤unit h) (i : n≤N)
    (functions : ℕ → ℕ) (step : ∀ j<n, functions (j+1) ≤ power L*functions j)
    (first : functions 0 ≤ power c*x) :
    functions n ≤ power (unit h)*x := by
  have iter (a) (ha : a≤n) : functions a ≤ power (a*L+c)*x := by
    induction a with
    | zero => simpa using first
    | succ a ih =>
      refine (step a ha).trans ((Nat.mul_le_mul_left _ (ih (by omega))).trans_eq ?_)
      rw [← mul_assoc,product,show L+(a*L+c)=(a+1)*L+c by ring]
  apply le_trans (iter n le_rfl)
  exact Nat.mul_le_mul_right _ (mono (by have := round_limit b; have := Nat.mul_le_mul_right L i; omega))

theorem inherited (large : 256≤unit h) (b : N≤rounds h L) (fix : 2*c≤unit h)
    (i : n≤N) (f : ℕ → ℕ) (step : ∀ j<n, f (j+1) ≤ power L*f j)
    (first : f 0≤power c*bundle h) :
    f n ≤ lower h 252 := by
  apply (growth b fix i f step first).trans
  apply (Nat.mul_le_mul_left _ (approximations h).2.1).trans
  rw [upper,product,lower]
  apply mono
  linarith only [large]

end AtgCheck.Halving.Scale
