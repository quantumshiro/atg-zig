import AtgCheck.TagRouteDelayed

/-! Explicit physical-volume upper bound O(2^g g^(1+κ−dκ) polylog g), counting the actual lifted sorting plan, local calls and reverse calls. -/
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

def polylog (A : ℝ) (j g : ℕ) := A*(2:ℝ)^g*(Real.log (g:ℝ))^j

def rate (κ t A : ℝ) (k : ℕ) := 14*factor t k*A*(2*(2/t)^(1+κ))

lemma npos {n : ℕ} (h : 2^g ≤ n) : 0 < n :=
  lt_of_lt_of_le (by positivity) h

lemma pay (u : 2 ≤ k) (A : ℝ) (j : ℕ) :
    ∀ᶠ g : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ polylog A j g → 2*n ≤ 2^(k*g) := by
  filter_upwards [logPower zero_lt_one j (2*A) zero_lt_one] with g h n e
  rw [Real.rpow_one,one_mul] at h
  have b : (g:ℝ) ≤ (2:ℝ)^g := by exact_mod_cast (Nat.lt_two_pow_self (n:=g)).le
  have x : 2*(n:ℝ) ≤ (2:ℝ)^(g+g) := by
    rw [pow_add]
    unfold polylog at e
    linarith only [e,mul_le_mul_of_nonneg_right (h.trans b) (by positivity : 0 ≤ (2:ℝ)^g)]
  exact (show 2*n ≤ (2:ℕ)^(g+g) by exact_mod_cast x).trans
    (Nat.pow_le_pow_right (by decide) (by simpa [two_mul] using Nat.mul_le_mul_right g u))

namespace Valid
variable (e : Valid κ d t)
include e

lemma estimate (k j : ℕ) (A : ℝ) :
    ∀ᶠ g : ℕ in atTop, ∀ l, window d t g l → ∀ n : ℕ, (n:ℝ) ≤ polylog A j g →
    ∀ P : Plan d k g l n,
      (P.volume (width κ l):ℝ) ≤
      rate κ t A k*(2:ℝ)^g*(Real.log (g:ℝ))^j*(g:ℝ)^(1+κ-d*κ) := by
  filter_upwards [e.heights 1,e.steps k,eventually_gt_atTop 0] with g h u v l z n x P
  have c := e.cost g l (h l z).1 z
  have a := Nat.cast_le (α:=ℝ) |>.mpr (P.bound (width κ l))
  push_cast at a
  have h₀ : 0 ≤ factor t k * (g:ℝ)^d :=
    (Nat.cast_nonneg _).trans (u l z)
  refine a.trans ?_
  have y := mul_le_mul_of_nonneg_left (u l z) (by norm_num : (0:ℝ) ≤ 14)
  have m := mul_le_mul y x (Nat.cast_nonneg _) (by positivity)
  refine (mul_le_mul m c (Nat.cast_nonneg _) (le_trans (by positivity) m)).trans_eq ?_
  rw [show 1+κ-d*κ = d+(1-d)*(1+κ) by ring,
    Real.rpow_add (by positivity : 0 < (g:ℝ)) d ((1-d)*(1+κ))]
  unfold polylog rate
  ring

end Valid
end Scale

end AtgCheck.TagRoute
