import AtgCheck.TagRouteDelayCost

/-! Uniform little-o bounds in epsilon form. For fixed precision and every allowed delayed height the constructed physical volume, and the address/time and local scan work, are negligible compared with R. -/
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

lemma tiny (A : ℝ) (j : ℕ) (z : x < 1+κ) (u : 0 < ε) :
    ∀ᶠ g : ℕ in atTop, A*(2:ℝ)^g*(Real.log (g:ℝ))^j*(g:ℝ)^x ≤ ε*R κ g := by
  filter_upwards [logPower (sub_pos.mpr z) j A u,eventually_gt_atTop 0] with g e p
  have h := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (g:ℝ)^x)
  rw [mul_assoc ε,← Real.rpow_add (by positivity),sub_add_cancel] at h
  have paid := h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) u.le)
  unfold StageDescent.Series.R StageDescent.Series.width
  push_cast
  linarith only [mul_le_mul_of_nonneg_right paid (by positivity : 0 ≤ (2:ℝ)^g)]

namespace Valid
variable (e : Valid κ d t)
include e

theorem delayed (A : ℝ) (j : ℕ) (s : 2 ≤ k) (u : 0 < ε) :
    ∀ᶠ g : ℕ in atTop, ∀ l, window d t g l → ∀ n : ℕ, 2^g ≤ n → (n:ℝ) ≤ polylog A j g →
      ∃ P : Plan d k g l n, (P.volume (width κ l):ℝ) ≤ ε*R κ g := by
  filter_upwards [e.schedule (k:=k) (by omega),pay s A j,e.estimate k j A,
    tiny (rate κ t A k) j (show 1+κ-d*κ < 1+κ from sub_lt_self _ e.slack) u]
    with g h a x y l w n v z
  let P := h l w n v (a n z)
  exact ⟨P,(x l w n z P).trans y⟩

lemma verify (A : ℝ) (j : ℕ) (u : 0 < ε) :
    ∀ᶠ g : ℕ in atTop, polylog A j g * g ≤ ε*R κ g := by
  simpa [polylog] using tiny A j (show 1 < 1+κ by linarith [e.exponent]) u

end Valid
end Scale

end AtgCheck.TagRoute
