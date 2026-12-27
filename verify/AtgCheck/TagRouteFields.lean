import AtgCheck.TagRouteAddresses

/-! Exact histogram count field length and a uniform conversion from address-width bounds to o(w). -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Scale
open StageDescent.Series
variable {κ d t v A B : ℝ} {g w r j b m h G : ℕ}

lemma width_cap (u : κ < 1) (pos : 0 < g) : width κ g ≤ g^2 := by
  have h := Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ g by exact_mod_cast pos) (show 1+κ ≤ (2:ℕ) by norm_num;linarith)
  rw [Real.rpow_natCast] at h
  apply Nat.ceil_le.mpr
  simpa using h

lemma fields (u : κ < 1) (pos : 0 < g) :
    Nat.clog 2 (width κ g+1) ≤ 2*Nat.clog 2 g + 1 := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_succ,Nat.mul_comm 2 (Nat.clog 2 g),pow_mul]
  have a := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) g) 2
  nlinarith only [width_cap u pos,a,show 1 ≤ g^2 by exact one_le_pow₀ pos]

lemma shortFields (u : κ < 1) :
    ∀ᶠ g : ℕ in atTop, Nat.clog 2 (width κ g+1) ≤ g := by
  filter_upwards [exponential zero_lt_one zero_lt_one 2 2,eventually_gt_atTop 0] with g h e
  rw [Real.rpow_one,one_mul,Real.rpow_natCast,Real.rpow_two] at h
  have l : 2*g^2 ≤ 2^g := by exact_mod_cast h
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  nlinarith only [l,width_cap u e,show 1 ≤ g^2 by exact one_le_pow₀ e]

lemma smaller (p : 0 < κ) (A : ℝ) (u : 0 < ε) :
    ∀ᶠ g : ℕ in atTop, A*g ≤ ε*width κ g := by
  filter_upwards [separate (show 1 < 1+κ by linarith) A u] with g h
  rw [Real.rpow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) u.le)

end Scale

end AtgCheck.TagRoute
