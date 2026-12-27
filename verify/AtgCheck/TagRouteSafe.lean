import AtgCheck.TagRouteIncrement

/-! For every fixed lower endpoint and slack, fix a sufficiently fine mesh before the word width is chosen. Every sufficiently large width then meets the budget. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Mesh
variable {σ H : ℝ} {m w : ℕ}

structure Safe (H σ ξ : ℝ) (m w : ℕ) : Prop where
  steps : 0 < m
  width : 0 < w
  error : H^7*(1/(m:ℝ))^2/σ + H^2*(1/(w:ℝ)) ≤ 1/(m:ℝ)*ξ

lemma safe (s : 0 < σ) (e : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ w : ℕ in atTop, Safe H σ ξ m w := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2*H^7/(σ*ξ))),eventually_gt_atTop 0] with m a b
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2*H^2*m/ξ)),eventually_gt_atTop 0] with w c d
  refine ⟨b,d,?_⟩
  have p : H^7*(1/(m:ℝ))^2/σ ≤ 1/(m:ℝ)*ξ/2 := by
    rw [div_lt_iff₀ (by positivity)] at a
    field_simp
    linarith only [a]
  have q : H^2*(1/(w:ℝ)) ≤ 1/(m:ℝ)*ξ/2 := by
    rw [div_lt_iff₀ e] at c
    field_simp
    linarith only [c]
  linarith

lemma Safe.tick [Fintype I] {q : I → Atom} {z u v : I → ℝ}
    (e : Safe H σ ξ m w) (r : Box.Regular q n H)
    (hs : 0 < s) (hσ : 0 < σ) (ht : σ ≤ t)
    (hz : 0 ≤ z) (hv : 0 ≤ v) (data : ∀ i, |u i| ≤ H^2)
    (rate : |b| ≤ 1) (dt : t-s = 1/(m:ℝ)*b)
    (cost : innerN n u (Box.arg q s z) - b*Family.value q n (Box.arg q s z) ≤ a)
    (hround : ∀ i, |v i - ((1/(m:ℝ)) • u) i| ≤ 1/(w:ℝ)) :
    Box.dual q n t (z+v) ≤ Box.dual q n s z + 1/(m:ℝ)*(a+ξ) := by
  have h := r.increment hs hσ ht hz hv data (by positivity) rate dt cost (by positivity) hround
  linarith only [e.error,h]

end Mesh

end AtgCheck.TagRoute
