import AtgCheck.ProbeFrame

/-! A family of fixed-radius columns and geodesic samples of their radial segments. The radius is measured in unscaled lengths. The diagonal cap includes the full rounding error. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

abbrev Layer (k : ℕ) := Option (Axis k)

variable [Laws]
structure Columns (p : Price ℚ (C × Layer k)) (M H δ : ℝ) : Prop where
  radius : 0 < M
  slack : 0 ≤ δ
  arm (j : C) (u : Axis k) : p.d (j,none) (j,some u) ≤ M + δ
  catalyst (j : C) (u : Axis k) : 2*M ≤ p.d (j,some u) (j,some (flip u)) + δ
  cross (j : C) (u v : Axis k) :
    p.d (j,some u) (j,some v) ≤ M * dist (dir u) (dir v) + 1 + 2*δ
  width (j l : C) (α : Layer k) : p.d (j,α) (l,α) ≤ H

namespace Columns
variable {p : Price ℚ (C × Layer k)} (h : Columns p M H δ)

lemma of_caps (pos : 0 < M) (e : 0 ≤ δ)
    (arm : ∀ j u, p.d (j,none) (j,some u) ≤ M + δ)
    (catalyst : ∀ j i, 2*M ≤ p.d (j,some (true,i)) (j,some (false,i)) + δ)
    (cross : ∀ j (u v : Axis k), u.2 ≠ v.2 →
      p.d (j,some u) (j,some v) ≤ (⌈√2*M⌉:ℤ) + δ)
    (width : ∀ j l α, p.d (j,α) (l,α) ≤ H) : Columns p M H δ := by
  refine ⟨pos,e,arm,?_,?_,width⟩
  · rintro j ⟨b,i⟩
    cases b
    · rw [d_comm]
      exact catalyst j i
    · exact catalyst j i
  intro j u v
  by_cases hv : u.2 = v.2
  · have uv : u = v ∨ v = flip u := by
      obtain ⟨b,i⟩ := u
      obtain ⟨d,l⟩ := v
      change i=l at hv
      subst l
      cases b <;> cases d <;> simp [flip]
    rcases uv with rfl|rfl
    · rw [d_self,dist_self]
      positivity
    rw [dir_flip,dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul,unit_dir]
    have tri := d_tri p (j,some u) (j,none) (j,some (flip u))
    rw [d_comm p _ (j,none)] at tri
    norm_num
    linarith [arm j u,arm j (flip u)]
  rw [perp hv]
  linarith [cross j u v hv,Int.ceil_lt_add_one (√2*M)]

include h in
lemma arm_lower (j : C) (u : Axis k) :
    M - 2*δ ≤ p.d (j,none) (j,some u) := by
  have tri := d_tri p (j,some u) (j,none) (j,some (flip u))
  rw [d_comm p _ (j,none)] at tri
  linarith [h.arm j (flip u),h.catalyst j u]

end Columns

abbrev Points (C : Type) (k : ℕ) := (C × Layer k) ⊕ (C × Ray k)

def anchor (j : C) (α : Layer k) : Points C k := .inl (j,α)
def sample (j : C) (x : Ray k) : Points C k := .inr (j,x)

structure Samples (p : Price ℚ (C × Layer k)) (q : Price ℚ (Points C k)) (M : ℝ) : Prop where
  keep (j l : C) (α β : Layer k) : q.d (anchor j α) (anchor l β) = p.d (j,α) (l,β)
  on (j : C) (x : Ray k) : x.radius ≤ M →
    Between q.d (anchor j none) (anchor j (some x.axis)) (sample j x) (x.radius / M)

lemma sample_columns [Finite C] [Nonempty C] (p : Price ℚ (C × Layer k)) (m : 0 < M) :
    ∃ q, Samples p q M := by
  let : Cube.Geodesic.Geometry ℚ := Cube.Geodesic.geometry (Rat.castHom ℂ)
  obtain ⟨Y,_,_,q,f,h,e⟩ := Cube.Geodesic.realize p
  let t (x : Ray k) : unitInterval :=
    ⟨min 1 (x.radius/M),le_min zero_le_one (div_nonneg x.nonneg m.le),min_le_left _ _⟩
  let g (z : C × Ray k) :=
    CAT.chord (f (z.1,none)) (f (z.1,some z.2.axis)) (t z.2)
  refine ⟨q.pull (Sum.elim f g),?_,?_⟩
  · intro j l α β
    rw [← e,Price.d_pull,Price.d_pull]
    rfl
  · intro j x r
    have he : (t x : ℝ) = x.radius / M :=
      min_eq_right ((div_le_one m).mpr r)
    simp only [Between,Price.d_pull,h,anchor,sample,Sum.elim_inl,Sum.elim_inr,g]
    exact ⟨by rw [dist_comm,CAT.dist_chord_left,he],by rw [CAT.dist_chord_right,he]⟩

end AtgCheck.Probe
