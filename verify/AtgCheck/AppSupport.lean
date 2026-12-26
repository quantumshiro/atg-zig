import AtgCheck.AppChambers
import AtgCheck.AppGreedy

/-! The symmetric cut oracle used by the arbitrary-dimensional grid
is exactly the support function of half the difference body. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]

open DiagonalPrice MeasureTheory
open scoped RealInnerProductSpace Pointwise

variable {I : Type} {A : I → Type} [Fintype I] [AddCommGroup C] [∀ i, AddCommGroup (A i)]
  (f : ∀ i, C →+ A i) (sep : Separates f) (x : I → E)
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Reading (I : Type) [Fintype I] := I ≃ Fin (Fintype.card I)
def readList (u : I → ℝ) : Reading I :=
  let e := Fintype.equivFin I
  e.trans (Tuple.sort fun k => - u (e.symm k)).symm
def totalSite (e : Reading I) := ∑ i, weight f (fun i => (e i).val) i • x i
def body := univ.image (totalSite f x)

lemma body_ne : (body f x).Nonempty := ⟨_, mem_image_of_mem _ (mem_univ (Fintype.equivFin I))⟩

variable [Finite C] [Nonempty I]

include sep in
lemma body_support (g : E) : support _ (body_ne f x) g = ordered f x g := by
  have height (e : Reading I) :
      ⟪g,totalSite f x e⟫ = bill f (fun i => (e i).val) (heights x g) := by
    simp [totalSite,bill,heights,inner_sum,real_inner_smul_right]
  apply le_antisymm
  · apply sup'_le
    intro y hy
    obtain ⟨e,_,rfl⟩ := mem_image.mp hy
    rw [height]
    exact greedy_max f sep (Fin.val_injective.comp e.injective) _
  have h := le_sup' (fun y => ⟪g,y⟫)
    (mem_image_of_mem (totalSite f x) (mem_univ (readList (heights x g))))
  rw [height] at h
  exact h

def difference := (body f x + (body f x).image (-·)).image ((1/2:ℝ) • ·)

omit [Finite C] [Nonempty I] in
lemma difference_ne : (difference f x).Nonempty :=
  ((body_ne f x).add ((body_ne f x).image _)).image _

include sep in
theorem symmetric_support (g : E) :
    support _ (difference_ne f x) g = (∫ t, level f (heights x g) t) / 2 := by
  have mirror : support _ ((body_ne f x).image (-·)) g = support _ (body_ne f x) (-g) := by
    apply le_antisymm
    · apply sup'_le
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      rw [inner_neg_right,← inner_neg_left]
      exact le_sup' _ hy
    apply sup'_le
    intro y hy
    simp [support]
    exact ⟨y,hy,le_rfl⟩
  have neg : heights x (-g) = -heights x g := by funext i; simp [heights]
  have h := body_ne f x
  unfold difference
  rw [(cut_integral f sep _).2,
    support_smul _ (h.add (h.image _)) _ (by norm_num),support_add _ _ h (h.image _),mirror,
    body_support f sep,body_support f sep,ordered,ordered,neg]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

include sep in
theorem body_width :
    W (body f x) = cutValue f x ∧ W (difference f x) = cutValue f x := by
  constructor
  · rw [W_eq (body_ne f x),meanWidth,(gaussian_identity f x sep).2,expectation,normalizer]
    simp_rw [body_support f sep]
  rw [W_eq (difference_ne f x),meanWidth,cutValue,normalizer]
  simp_rw [symmetric_support f sep]
  rw [integral_div]
  ring

end AtgCheck.Abelian
