import AtgCheck.PlatformItinerary

/-! For every running height choose a whole positive number of
permutation jobs within a factor of two of the requested volume. -/
noncomputable section
namespace AtgCheck.TagRoute.Call.Center
open StageDescent StageDescent.Series Filter
open scoped Classical

def Wide (k : ℕ) (κ : ℝ) (n : ℕ) :=
  ∀ g : ℕ, n^2 ≤ g → g ≤ width κ g ∧ 4*k*g ≤ width κ g

theorem wide (k : ℕ) {κ : ℝ} (p : 0 < κ) : ∀ᶠ n in atTop, Wide k κ n := by
  obtain ⟨n₀,h⟩ := eventually_atTop.mp
    (AtgCheck.TagRoute.Scale.separate (x:=1) (y:=1+κ) (by linarith) (4*k+1)
      (by norm_num : (0:ℝ)<1))
  filter_upwards [eventually_ge_atTop n₀] with n hn g hg
  have f := h g (hn.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) n).trans hg))
  rw [one_mul,Real.rpow_one] at f
  have e : (4*k+1)*g ≤ width κ g := by exact_mod_cast (f.trans (Nat.le_ceil _))
  rw [Nat.add_mul,Nat.one_mul] at e
  omega

theorem round {v d : ℕ} (pos : 0 < d) (h : d ≤ v) :
    ∃ t : ℕ, v ≤ t*d ∧ t*d ≤ 2*v := by
  refine ⟨v/d+1,?_,?_⟩
  · rw [Nat.add_mul,Nat.one_mul]
    have e := Nat.mod_add_div v d
    rw [Nat.mul_comm d] at e
    have := Nat.mod_lt v pos
    omega
  rw [Nat.add_mul,Nat.one_mul]
  have := Nat.div_mul_le_self v d
  omega

theorem jobs {r : Rate} {c : Config r} {n k i E : ℕ}
    (a : c.Valid n) (h : Wide k r.κ n) (small : r.κ ≤ 1)
    (rails : Rails c.A n E) (Y : ℕ) (hi : i < a.schedule.J) :
    let g := a.schedule.g i
    let w := width r.κ g
    let d := volume (c.params rails Y (Nat.cast_nonneg _)).base i
    g ≤ w ∧ 4*k*g ≤ w ∧ ∃ t : ℕ, d ≤ t*(2^g*w) ∧ t*(2^g*w) ≤ 2*d := by
  obtain ⟨lo,fee⟩ := h _ (a.schedule.running hi)
  refine ⟨lo,fee,round (Nat.mul_pos (by positivity)
    ((a.schedule.cut_pos.trans_le (a.schedule.running hi)).trans_le lo)) ?_⟩
  have bound := a.call small hi
  exact ((Nat.le_mul_of_pos_left _ (Tpos (n:=n))).trans
    ((Nat.le_mul_of_pos_right _ (pow_pos hpos 8)).trans bound)).trans
      ((start_low r.pos.le (Nat.cast_nonneg Y)).trans (volume.lower ..))

end AtgCheck.TagRoute.Call.Center
