import AtgCheck.BarEstimates

/-! A complete (10.7) certificate for the strong list selector.
The arithmetic fields after repacking are those in Estimates. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V W : Type} [Field H] [Fintype H] [Fintype I] [Fintype V] [Fintype W]
  {c : Grid H V} {f : V → Rows H I} {M : J → H →+ Bits I} {p : Pick H J}
  {N : Network V} {x D : ℝ} {R : ℕ}
variable {K : ℕ} {o : W → c.Root} {y : W → c.Lane I → ℝ}
  {m : ℝ} {f' : c.Root → c.Lane I → ℝ}

theorem mixing {z : ℝ} {d : ℕ} {w : W → c.Lane I → Fin d → ℝ}
    (a : Balanced N f M R x D c p) (b : Bounded o f M p y) (co : Owner c K o)
    (s : ∑ v, rms2 (f v) ≤ Fintype.card V*(D*x)^2)
    (hx : 0≤x) (hz : 0≤z) (hr : D^2≤R) (cap : ∀ v g i, f v g i ≤ z)
    (cut : ∀ v, (o v).1 ∈ bad f c.stripe x p → ∀ l, y v l ≤ x)
    (hy : ∀ v l, 0≤y v l)
    (hw : ∀ v l i, 0 ≤ w v l i) (load : ∀ v l, ∑ i, w v l i ≤ y v l) :
    Estimates (nodes V H I) R D x (barConstant K d) z y w := by
  obtain ⟨lo,hi⟩ := counts a co
  refine estimates hx (by positivity) hr (by exact_mod_cast lo) (by exact_mod_cast hi) hy
    (maximum_mean a b hx cut) (peak a b hz cap) ?_ hw load
  exact (bar_tail a b co s).trans (by
    linarith only [show 0≤(K:ℝ)*nodes V H I*(D*x)^2 by positivity])

end AtgCheck.Repack
