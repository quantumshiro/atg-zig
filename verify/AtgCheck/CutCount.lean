import AtgCheck.ReplicaLoad
import AtgCheck.GroupTrees

/-! The total cut length uses each incident field once, including an
edge with both endpoints exceptional. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V W : Type} [Field H] [Fintype H] [Fintype I] [Fintype V] [Fintype W]
  {c : Grid H V} {f : V → Rows H I} {M : J → H →+ Bits I} {p : Pick H J}
  {N : Network V} {x D : ℝ} {R : ℕ}

namespace Network
variable (N) (S : Finset V)
def removed := univ.filter fun z : V × Fin N.d => z.1 ∈ S ∨ (N.e z).1 ∈ S

lemma side (S : Finset V) (d : ℕ) :
    (univ.filter fun z : V × Fin d => z.1 ∈ S).card = S.card*d := by
  have e : (univ.filter fun z : V × Fin d => z.1 ∈ S) = S ×ˢ univ := by
    ext
    simp
  simp [e]

theorem twice : (N.removed S).card ≤ 2*N.d*S.card := by
  let t := univ.filter fun z : V × Fin N.d => z.1 ∈ S
  have h : N.removed S ⊆ t ∪ t.image N.e.symm := by
    intro z hz
    rcases (mem_filter.mp hz).2 with s|d
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,s⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨N.e z,mem_filter.mpr ⟨mem_univ _,d⟩,
        N.e.symm_apply_apply _⟩)
  have u : t.card = S.card*N.d := side S N.d
  refine ((card_le_card h).trans (card_union_le ..)).trans ?_
  rw [card_image_of_injective _ N.e.symm.injective,u]
  exact le_of_eq (by ring)

def length (L B : ℕ) := (N.removed S).card*L*B

theorem cut_length {r D : ℝ} {A L B : ℕ} (coef : ℝ)
    (q : (S.card:ℝ)*A ≤ coef*Fintype.card V*D^2*r^2) :
    (N.length S L B:ℝ)*A ≤
      2*coef*N.d*D^2*r^2*(Fintype.card V*L)*B := by
  have a : ((N.removed S).card:ℝ) ≤ 2*N.d*S.card := by exact_mod_cast N.twice S
  rw [length]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right a (show 0≤(L:ℝ)*B*A by positivity),
    mul_le_mul_of_nonneg_left q (show 0≤(2:ℝ)*N.d*L*B by positivity)]

end Network
end AtgCheck.Repack
