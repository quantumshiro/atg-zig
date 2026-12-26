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

namespace Euclidean
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
variable [Fintype I] {L : Layout F I} {s : Finset F}
    {v : I → ℂ} {u : ℝ}

def bound (L : Layout F I) : Bound I :=
  fun v u => ∀ p : Rates ℂ F, p.d = dist → v ≠ 0 → p (tensorObj L v) ≤ u

def spatial (p : Rates ℂ F) (h : p.d = dist) : Spatial ℂ F :=
  ⟨⟨p,PriceCorrespondence.holds.price (WidthScale.holds.notNF ℂ) p⟩,h⟩

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] [Nontrivial F] in
theorem all : bound L v u ↔ ∀ p : Spatial ℂ F, Fits p.1 (tensorObj L v) u := by
  constructor
  · exact fun h p ne => h ⟨p.1,PriceCorrespondence.holds.rates p.1⟩ p.2 (tensorObj_ne.mp ne)
  exact fun h p e ne => h (spatial p e) (tensorObj_ne.mpr ne)

theorem upper (h : bound L v u) (nz : v ≠ 0) : P (tensorObj L v) ≤ u := by
  have c := High.basics.all ℂ F
  obtain ⟨p,ep⟩ := c.attains (c.exists_spatial ⟨selectPrice F,selected_distance F⟩)
    (tensorObj L v)
  rw [←ep]
  exact all.mp h p (tensorObj_ne.mpr nz)

theorem shared (B : Bundle F) (p : Rates ℂ F) (h : p.d = dist) :
    p (tensorObj B.layout (B.Y ℂ)) = B.charge W :=
  (High.basics.all ℂ F).ideal (spatial p h) B

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] [Nontrivial F] in
theorem powers (t : ℕ) : Powers (bound L) (bound (L.pow t)) := by
  intro v w u h le
  apply all.mpr
  intro p
  have eq : tensorObj (L.pow t) (tensor v) = ∏ i, tensorObj L (v i) :=
    Raw.pi_obj (fun i => Raw.of L (v i))
  rw [eq]
  exact fun nz => (Fits.prod (fun i => all.mp (h i) p) nz).trans le

omit [Nontrivial F] in
theorem laws (on : L.supp ⊆ s) (w : W s ≤ 3) : Laws (bound L) where
  scale c h p hp nz := by
    apply (Laurent.scaling p _ _ c).trans
    exact h p hp (fun e => nz (by rw [e,smul_zero]))
  sum {J} _ _ {v} {u} h := by
    apply all.mpr
    intro p
    let := High.patch
    have b := Fits.sum (fun j => all.mp (h j) p) on
    rw [p.wid_eq] at b
    apply b.mono
    have g := mul_le_mul_of_nonneg_right w (bits_nonneg J)
    simpa only [bits,Nat.card_eq_fintype_card] using add_le_add_right g u

omit [Nontrivial F] in
lemma diameter (hw : W s ≤ 3) : Metric.diam (s:Set F) ≤ 3 := by
  apply Metric.diam_le_of_forall_dist_le (by norm_num)
  intro x hx y hy
  rw [←W_pair]
  exact (W_mono (show ({x,y}:Finset F) ⊆ s from
    insert_subset hx (singleton_subset_iff.mpr hy))).trans hw

end Euclidean
namespace PlaneLaw
variable [Fintype I] {L : Layout Plane I} {s : Finset Plane}

theorem shared (B : Bundle Plane) (p : Rates ℂ Plane) (h : p.d = dist) :
    p (tensorObj B.layout (B.Y ℂ)) = B.charge W := Euclidean.shared B p h

theorem powers (t : ℕ) : Powers (Laurent.Bound L) (Laurent.Bound (L.pow t)) :=
  Euclidean.powers t

theorem laws (on : L.supp ⊆ s) (w : W s ≤ 3) : Laws (Laurent.Bound L) :=
  Euclidean.laws on w

end PlaneLaw
end AtgCheck.Transfer
