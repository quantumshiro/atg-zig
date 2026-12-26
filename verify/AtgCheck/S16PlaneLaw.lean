import AtgCheck.S16Copies
import AtgCheck.SoftSum

/-! The price used in §16 is tested simultaneously on all complex
systems, including systems without a homogeneity hypothesis. -/
noncomputable section
namespace AtgCheck.Transfer
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical
open Finset PerCopy
variable {S I J : Type} {t q b : ℕ} {E : ℝ}

namespace PlaneLaw
variable [Fintype I] {L : Layout Plane I} {s : Finset Plane}
    {v : I → ℂ} {u : ℝ}

def spatial (p : Rates ℂ Plane) (h : p.d = dist) : Spatial ℂ Plane :=
  ⟨⟨p,PriceCorrespondence.holds.price (WidthScale.holds.notNF ℂ) p⟩,h⟩

theorem all : Laurent.Bound L v u ↔ ∀ p : Spatial ℂ Plane, Fits p.1 (tensorObj L v) u := by
  constructor
  · exact fun h p ne => h ⟨p.1,PriceCorrespondence.holds.rates p.1⟩ p.2 (tensorObj_ne.mp ne)
  exact fun h p e ne => h (spatial p e) (tensorObj_ne.mpr ne)

theorem upper (h : Laurent.Bound L v u) (nz : v ≠ 0) : P (tensorObj L v) ≤ u := by
  have c := High.basics.all ℂ Plane
  obtain ⟨p,ep⟩ := c.attains (c.exists_spatial ⟨selectPrice Plane,selected_distance Plane⟩)
    (tensorObj L v)
  rw [←ep]
  exact all.mp h p (tensorObj_ne.mpr nz)

theorem shared (B : Bundle Plane) (p : Rates ℂ Plane) (h : p.d = dist) :
    p (tensorObj B.layout (B.Y ℂ)) = B.charge W :=
  (High.basics.all ℂ Plane).ideal (spatial p h) B

theorem powers (t : ℕ) : Powers (Laurent.Bound L) (Laurent.Bound (L.pow t)) := by
  intro v w u h le
  apply all.mpr
  intro p
  have eq : tensorObj (L.pow t) (tensor v) = ∏ i, tensorObj L (v i) :=
    Raw.pi_obj (fun i => Raw.of L (v i))
  rw [eq]
  exact fun nz => (Fits.prod (fun i => all.mp (h i) p) nz).trans le

theorem laws (ne : s.Nonempty) (on : L.supp ⊆ s) (w : W s ≤ 3) : Laws (Laurent.Bound L) where
  scale c h p hp nz := by
    apply (Laurent.scaling p _ _ c).trans
    exact h p hp (fun e => nz (by rw [e,smul_zero]))
  sum {J} _ _ {v} {u} h := by
    let _ : Nonempty s := ne.to_subtype
    have supp : L.supp ⊆ Set.range (Subtype.val : s → Plane) :=
      fun x hx => ⟨⟨x,on hx⟩,rfl⟩
    have width (p : Rates ℂ Plane) (hp : p.d = dist) : p.width (Subtype.val : s → Plane) ≤ 3 := by
      let := High.patch
      exact ((spatial p hp).wid_eq s).le.trans w
    simpa only [bits,Nat.card_eq_fintype_card] using Laurent.Bound.sum L v _ supp width h

lemma diameter (hw : W s ≤ 3) : Metric.diam (s:Set Plane) ≤ 3 := by
  apply Metric.diam_le_of_forall_dist_le (by norm_num)
  intro x hx y hy
  rw [←W_pair]
  exact (W_mono (show ({x,y}:Finset Plane) ⊆ s from
    insert_subset hx (singleton_subset_iff.mpr hy))).trans hw

end PlaneLaw
end AtgCheck.Transfer
