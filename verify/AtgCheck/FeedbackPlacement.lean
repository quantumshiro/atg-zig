import AtgCheck.FeedbackRank

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Router
open Equiv

/-! Complete the residue assignment by matching the unused positions
in order. Each column now contains exactly R selected bundles. -/

namespace Selection
variable {N U R : ℕ} (s : Selection N U R)

def used (i : Fin N) : Finset (Fin U) := univ.image (s.residue i)

lemma size (i : Fin N) : (s.used i).card = (s.row i).card := by
  rw [used,card_image_of_injective _ (s.injective i),card_univ,Fintype.card_coe]

def selected (i : Fin N) : {x // x ∈ s.row i} ≃ {x // x ∈ s.used i} := by
  let f (x : {x // x ∈ s.row i}) : {x // x ∈ s.used i} :=
    ⟨s.residue i x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  apply Equiv.ofBijective f
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun x y h => s.injective i (congrArg Subtype.val h),
      by simp only [Fintype.card_coe,s.size]⟩

def rest (i : Fin N) : {x // x ∉ s.row i} ≃o {x // x ∉ s.used i} :=
  (Fintype.orderIsoFinOfCardEq {x // x ∉ s.row i} rfl).symm.trans
    (Fintype.orderIsoFinOfCardEq {x // x ∉ s.used i} (by
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,
        Fintype.card_congr (s.selected i)]))

def shift (i : Fin N) : Perm (Fin U) :=
  Equiv.subtypeCongr (s.selected i) (s.rest i).toEquiv

theorem active (i : Fin N) (x : s.row i) : s.shift i x = s.residue i x := by
  simp only [shift,Equiv.subtypeCongr,Equiv.trans_apply,sumCompl_symm_apply_of_pos x.2]
  rfl

theorem vacant (i : Fin N) {x y : Fin U} (hx : x ∉ s.row i) (hy : y ∉ s.row i) (lt : x < y) :
    s.shift i x < s.shift i y := by
  simp only [shift,Equiv.subtypeCongr,Equiv.trans_apply,
    sumCompl_symm_apply_of_neg hx,sumCompl_symm_apply_of_neg hy]
  exact (s.rest i).strictMono (show (⟨x,hx⟩ : {z // z ∉ s.row i}) < ⟨y,hy⟩ from lt)

def source (j : Fin U) (k : Fin R) : Fin N := (s.rankPair.symm (k,j)).1

def column (j : Fin U) := univ.image (s.source j)

lemma determined {x y : s.Item} (h : x.1 = y.1) (e : (s.rankPair x).2 = (s.rankPair y).2) :
    x = y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨k,y⟩
  change i = k at h
  subst k
  exact congrArg (Sigma.mk i) (s.injective i e)

lemma source_inj (j : Fin U) : Function.Injective (s.source j) := by
  intro k l e
  have eq := s.determined (x:=s.rankPair.symm (k,j)) (y:=s.rankPair.symm (l,j)) e (by simp)
  exact congrArg Prod.fst (s.rankPair.symm.injective eq)

theorem balanced (j : Fin U) : (s.column j).card = R := by
  rw [column,card_image_of_injective _ (s.source_inj j),card_univ,Fintype.card_fin]

theorem marked (i : Fin N) (j : Fin U) : i ∈ s.column j ↔ ∃ x : s.row i, s.shift i x = j := by
  constructor
  · intro h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    let p := s.rankPair.symm (k,j)
    refine ⟨p.2,(s.active _ _).trans ?_⟩
    exact congrArg Prod.snd (s.rankPair.apply_symm_apply (k,j))
  rintro ⟨x,h⟩
  rw [s.active] at h
  let u := s.rankPair ⟨i,x⟩
  change u.2 = j at h
  rw [←h]
  exact mem_image.mpr ⟨u.1,mem_univ _,congrArg Sigma.fst (s.rankPair.symm_apply_apply ⟨i,x⟩)⟩

end Selection
end Router
end AtgCheck.Feedback
