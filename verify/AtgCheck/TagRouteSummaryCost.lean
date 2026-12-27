import AtgCheck.TagRouteUniformity

/-! Checking O(h) bits per parent and per physical first child has negligible cost. Multiplicities and all admissible heights are quantified simultaneously. -/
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

lemma simultaneous {P : ℕ → ℕ → Prop}
    (u : ∀ᶠ g : ℕ in atTop, ∀ h, allowed h g → P h g) :
    ∀ᶠ h : ℕ in atTop, ∀ g, allowed h g → P h g := by
  filter_upwards [uniform u] with h t g a
  exact t g a h a

namespace Valid
variable (e : Valid κ d t)
include e

theorem summaries (A : ℝ) (b : ℕ) (p : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ g, allowed h g → ∀ m y : ℕ,
      y*(R κ (first t b g):ℝ) ≤ A*(m*(R κ g:ℝ)) →
      h*(m+(y:ℝ)) ≤ ε*(m*(R κ g:ℝ)) := by
  apply simultaneous
  filter_upwards [fitsSummary e.scale e.shrink b,height b e.scale e.shrink,
    largeWord e.scale e.shrink b e.exponent ((A+1)/ε)] with g s z w h a m y caps
  let f := first t b g
  have q : R κ f ≤ R κ g := by
    have u : 0 ≤ 1+κ := by linarith [e.exponent]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) z.1.le)
      (Nat.ceil_mono (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr z.1.le) u))
  have r : (h:ℝ)*width κ f ≤ R κ f := by
    exact_mod_cast Nat.mul_le_mul_right (width κ f) (s h a)
  have u : (h*(m+(y:ℝ)))*width κ f ≤ (A+1)*(m*(R κ g:ℝ)) := by
    have b := Nat.cast_le (α:=ℝ) |>.mpr q
    linarith only [mul_le_mul_of_nonneg_left (r.trans b) (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) y),caps]
  have c := (div_le_iff₀ p).mp w
  have l : 0 < (width κ f:ℝ) := by
    have f₀ : 0 < f := by
      have g₀ : 0 < g := Nat.zero_lt_of_lt z.1
      have e' := lt_of_lt_of_le (by have := e.scale; positivity) z.2.1
      exact Nat.cast_pos.mp e'
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  apply le_of_mul_le_mul_right _ l
  change A+1 ≤ (width κ f:ℝ)*ε at c
  linarith only [u,mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (m*(R κ g:ℝ)))]

end Valid
end Scale

end AtgCheck.TagRoute
