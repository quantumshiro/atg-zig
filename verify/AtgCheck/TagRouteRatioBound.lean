import AtgCheck.TagRouteShort

/-! Both first-child width inequalities with the exact floor, subtraction and ceiling. The lower bound fixes the structural slot duplication factor before the choice of b₀. -/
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

lemma above (pos : 0 < κ) (small : κ < 1) (a : 0 < t) :
    ∀ᶠ g : ℕ in atTop, ∀ j : ℕ, 7/8*t*g ≤ (j:ℝ) →
      t^(1+κ)/2 * width κ g ≤ (width κ j:ℝ) := by
  have u := Real.rpow_le_rpow_of_exponent_ge
    (show (0:ℝ)<7/8 by norm_num) (show (7:ℝ)/8≤1 by norm_num)
    (show 1+κ ≤ (2:ℕ) by norm_num; linarith)
  rw [Real.rpow_natCast] at u
  have h : (3:ℝ)/4 ≤ (7/8:ℝ)^(1+κ) := by linarith only [u]
  filter_upwards [eventually (add_pos zero_lt_one pos) 2] with g e j z
  have b := Real.rpow_le_rpow (by positivity) z (add_pos zero_lt_one pos).le
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) a.le] at b
  have l : (width κ g:ℝ) ≤ 3/2*(g:ℝ)^(1+κ) := by
    unfold StageDescent.Series.width
    linarith only [e,Nat.ceil_lt_add_one (by positivity : 0 ≤ (g:ℝ)^(1+κ))]
  have k := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ t^(1+κ)*(g:ℝ)^(1+κ))
  linarith only [b,k,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ t^(1+κ)),
    show (j:ℝ)^(1+κ) ≤ (width κ j:ℝ) from Nat.le_ceil _]

theorem ratio (e : Valid κ d t) (a : v < 1+κ) (b : ℕ) :
    ∀ᶠ g : ℕ in atTop,
      0 < first t b g ∧ first t b g < g ∧
      t^(1+κ)/2 * width κ g ≤ (width κ (first t b g):ℝ) ∧
      (width κ (first t b g):ℝ) ≤ t^v * width κ g := by
  filter_upwards [height b e.scale e.shrink,above e.exponent e.small e.scale,
    below e.exponent e.scale e.shrink a,eventually_gt_atTop 0] with g h u l nz
  have p : 0 < (first t b g:ℝ) := lt_of_lt_of_le (by have := e.scale; positivity) h.2.1
  exact ⟨Nat.cast_pos.mp p,h.1,u _ h.2.1,l _ h.2.2.1⟩

end Scale

end AtgCheck.TagRoute
