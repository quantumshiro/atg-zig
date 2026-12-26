import AtgCheck.SmoothGrid

/-! From (10.5) and a common list satisfying (10.6) to a single
balanced regrouping of an arbitrary finite regular network. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V : Type} [Field H] [Fintype H] [Fintype I] [Fintype J] [Fintype V]

structure Balanced (N : Network V) (f : V → Rows H I) (M : J → H →+ Bits I)
    (R : ℕ) (x D : ℝ) (c : Grid H V) (p : Pick H J) : Prop where
  scale : c.R = R
  number : Fintype.card V ≤ ∑ v, c.low v ∧ (∑ v, c.low v) ≤ 6*Fintype.card V
  adjacent : ∀ v w, N.near v w → c.t v ≤ 4*N.d*c.t w
  price : ∀ v, c.t v * μ (f v) ≤ R*x
  exceptions : ((bad f c.stripe x p).card:ℝ)*Fintype.card H ≤ 2*Fintype.card V * D^2 * R^2
  energy : deviations f c.groups M p ≤ 4*squared f
  ordinary : ∀ v, v ∉ bad f c.stripe x p → ∀ k,
    (𝔼 q, 𝔼 i, c.total f M p v k q i) ≤ 2*R*x

variable {f : V → Rows H I} {M : J → H →+ Bits I} {r q : ℕ} {x D : ℝ}

theorem balance [Nonempty J] (N : Network V) (e : Fin q × Fin (2^r) ≃ H)
    (sm : Smooth M (1/(↑(2^r : ℕ)))) (hx : 0<x)
    (hD : 1≤D) (large : D^2≤2^r) (ha : ∀ v, 0 ≤ μ (f v))
    (budget : ∑ v, μ (f v) ≤ Fintype.card V*x)
    (first : ∀ v, μ (f v) ≤ D*x)
    (second : ∑ v, rms2 (f v) ≤ Fintype.card V*(D*x)^2) :
    ∃ c p, Balanced N f M (2^r) x D c p := by
  have lim (v) : μ (f v) ≤ 2^r*x :=
    (first v).trans (mul_le_mul_of_nonneg_right (by nlinarith) hx.le)
  obtain ⟨b,⟨h,t⟩,_⟩ := N.exists_sizes hx.le lim
  let c := Network.grid e h
  have u : Smooth M (1/c.R) := sm
  obtain ⟨p,hp,hq⟩ := choice f c.shape u hx second
  refine ⟨c,p,rfl,Network.bases e h t hx ha budget,
    Network.ratio e h,Network.local_cap e h,hp,hq,?_⟩
  intro v hv k
  exact c.mean_good f M k hv hx.le (Network.local_cap e h v)

end AtgCheck.Repack
