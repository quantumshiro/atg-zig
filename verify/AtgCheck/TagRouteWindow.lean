import AtgCheck.TagRouteRatioBound

/-! Arbitrary delayed heights, uniformly throughout the prescribed interval. It is eventually nonempty, both endpoints diverge, and every such height is at most g/2. -/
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

def window (d t : ℝ) (g l : ℕ) :=
  t/2 * (g:ℝ)^(1-d) ≤ l ∧ (l:ℝ) ≤ 2/t * (g:ℝ)^(1-d)

namespace Valid
variable (e : Valid κ d t)
include e

lemma positiveTime : 0 < 1-d := by linarith only [e.tenth]
lemma slack : 0 < d*κ := mul_pos e.positive e.exponent

lemma exists_l :
    ∀ᶠ g : ℕ in atTop, ∃ l, window d t g l := by
  have u := e.scale
  have p : t/2 < 2/t := (lt_div_iff₀ u).mpr (by nlinarith [e.shrink])
  filter_upwards [eventually e.positiveTime (1/(2/t - t/2))] with g h
  refine ⟨⌈t/2*(g:ℝ)^(1-d)⌉₊,Nat.le_ceil _,?_⟩
  linarith only [(div_le_iff₀ (sub_pos.mpr p)).mp h,
    Nat.ceil_lt_add_one (by positivity : 0 ≤ t/2*(g:ℝ)^(1-d))]

theorem heights (u : ℕ) :
    ∀ᶠ g : ℕ in atTop, ∀ l, window d t g l → u ≤ l ∧ 2*l ≤ g := by
  have t₀ := e.scale
  filter_upwards [eventually e.positiveTime (u/(t/2)),
    separate (show 1-d < 1 by linarith [e.positive]) (4/t) zero_lt_one] with g h e' l a
  rw [Real.rpow_one,one_mul] at e'
  constructor
  · exact_mod_cast ((div_le_iff₀ (by positivity : 0 < t/2)).mp h).trans
      (by linarith only [a.1] : (g:ℝ)^(1-d)*(t/2) ≤ l)
  have q : 2*(2/t) = 4/t := by ring
  exact_mod_cast (show 2*(l:ℝ) ≤ g by rw [← q] at e'; linarith only [a.2,e'])

end Valid
end Scale

end AtgCheck.TagRoute
