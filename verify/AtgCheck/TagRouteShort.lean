import AtgCheck.TagRouteGrowth

/-! The first height is positive and below its parent eventually. Its padded width is covered by the activation padding, for every fixed integer offset b₀. -/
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

structure Valid (κ d t : ℝ) : Prop where
  exponent : 0 < κ
  small : κ < 1
  positive : 0 < d
  tenth : d < 1/10
  pack : 1+10*d < (1+κ)*(1-d)
  scale : 0 < t
  shrink : t < 1

theorem select (k : 0 < κ) (u : κ < 1) (a : 0 < t) (b : t < 1) :
    Valid κ (κ/24) t :=
  ⟨k,u,by positivity,by linarith,by nlinarith,a,b⟩

def first (t : ℝ) (b g : ℕ) := ⌊t*g⌋₊ - b

lemma height (b : ℕ) (u : 0 < t) (a : t < 1) :
    ∀ᶠ g : ℕ in atTop, first t b g < g ∧ 7/8*t*g ≤ (first t b g:ℝ) ∧
      (first t b g:ℝ) ≤ t*g ∧ first t b g + b = ⌊t*g⌋₊ := by
  have e := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (8*(b+1)/t))
  filter_upwards [e,eventually_gt_atTop 0] with g a' v
  have q := (div_le_iff₀ u).mp a'
  have r := Nat.lt_floor_add_one (t*g)
  have h : b ≤ ⌊t*g⌋₊ := by
    exact_mod_cast (show (b:ℝ) ≤ (⌊t*g⌋₊:ℝ) by linarith only [q,r])
  have upper := Nat.floor_le (by positivity : 0 ≤ t*g)
  refine ⟨?_,?_,?_,Nat.sub_add_cancel h⟩
  · have z : (first t b g:ℝ) ≤ t*g := by
      rw [first,Nat.cast_sub h]
      linarith only [upper,Nat.cast_nonneg (α:=ℝ) b]
    exact_mod_cast z.trans_lt ((mul_lt_mul_of_pos_right a (Nat.cast_pos.mpr v)).trans_eq (one_mul _))
  · rw [first,Nat.cast_sub h]
    linarith only [q,r]
  rw [first,Nat.cast_sub h]
  linarith only [upper,Nat.cast_nonneg (α:=ℝ) b]

lemma below (pos : 0 < κ) (a : 0 < t) (shrink : t < 1) (p : v < 1+κ) :
    ∀ᶠ g : ℕ in atTop, ∀ j : ℕ, (j:ℝ) ≤ t*g →
      (width κ j:ℝ) ≤ t^v * width κ g := by
  have e := Real.rpow_lt_rpow_of_exponent_gt a shrink p
  filter_upwards [eventually (add_pos zero_lt_one pos) (1/(t^v-t^(1+κ)))] with g h j z
  have l := (div_le_iff₀ (sub_pos.mpr e)).mp h
  have y := Real.rpow_le_rpow (by positivity) z (add_pos zero_lt_one pos).le
  rw [Real.mul_rpow a.le (by positivity)] at y
  unfold StageDescent.Series.width
  linarith only [y,l,Nat.ceil_lt_add_one (by positivity : 0 ≤ (j:ℝ)^(1+κ)),
    mul_le_mul_of_nonneg_left (Nat.le_ceil ((g:ℝ)^(1+κ))) (by positivity : 0 ≤ t^v)]

end Scale

end AtgCheck.TagRoute
