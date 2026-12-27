import AtgCheck.TagRouteFields

/-! All addresses and histograms together cost o(mR) per cell. In particular the ordinary spectral sum fee is ≤ U/(2M), uniformly over all multiplicities and cell counts. -/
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

namespace Valid
variable (e : Valid κ d t)
include e

lemma charged (A : ℝ) (a : 0 ≤ A) (depth cost : ℕ) (u : 0 < ε) :
    ∀ᶠ g : ℕ in atTop, ∀ m : ℕ,
      A*Digit.Stage.size m g cost (width κ g) depth ≤ ε*(m*(width κ g:ℝ)) := by
  filter_upwards [shortFields e.small,smaller e.exponent (A*(1+depth*(cost:ℝ))) u]
    with g h z m
  have q : (Digit.Stage.size m g cost (width κ g) depth:ℝ) ≤ m*(g+depth*(cost:ℝ)*g) := by
    unfold Digit.Stage.size
    push_cast
    have l := Nat.cast_le (α:=ℝ) |>.mpr h
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left l (by positivity))) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left q a,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) m)]

lemma fees (M : ℕ) (p : 0 < M) (k depth cost : ℕ) :
    ∀ᶠ g : ℕ in atTop, ∀ m a : ℕ,
      (a:ℝ)*(2*(k:ℝ)*Digit.Stage.size (m*2^g) g cost (width κ g) depth) ≤
        a*(m*(R κ g:ℝ))/(2*(M:ℝ)) := by
  have u : 0 < (M:ℝ) := Nat.cast_pos.mpr p
  filter_upwards [e.charged (2*(k:ℝ)) (by positivity) depth cost
    (show 0 < 1/(2*(M:ℝ)) by positivity)] with g z m a
  have h := mul_le_mul_of_nonneg_left (z (m*2^g)) (Nat.cast_nonneg (α:=ℝ) a)
  unfold StageDescent.Series.R
  push_cast at h ⊢
  exact h.trans_eq (by ring)

end Valid
end Scale

end AtgCheck.TagRoute
