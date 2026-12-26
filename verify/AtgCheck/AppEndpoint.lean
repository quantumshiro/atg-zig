import AtgCheck.AppRegisters
import AtgCheck.AppTranslation
import AtgCheck.AppSlice

/-! Endpoint change of basis for a chain of translated tensor copies.
Input data are a starting codeword c and intermediate differences d.
The last codeword is c + t d. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]

open Copy Copy.LabelMask
variable [AddCommGroup C] [Fintype C] (M : Ket E D) (a b : E) (t : D → C)

def holder : Ket E (C × D) where
  X := (C × C) × M.X
  lay := (Layout.wire a b C).prod M.lay
  word z := ((z.1,z.1+t z.2),M.word z.2)
  inj := fun _ _ h => Prod.ext (congrArg (fun z => z.1.1) h) (M.inj (congrArg Prod.snd h))

lemma sees_holder (s : E) (u v : C × D) :
    (holder M a b t).sees s u v ↔
      ((s = a → u.1 = v.1) ∧ (s = b → u.1+t u.2 = v.1+t v.2)) ∧ M.sees s u.2 v.2 := Iff.rfl

abbrev EndIndex (M : Ket E D) (C : Type) [Fintype C] := (Index C × Index C) × M.X
abbrev endLayout (C : Type) [Fintype C] := (Layout.wire a b (Index C)).prod M.lay
def height (z : EndIndex M C) : ℤ := (z.1.1.val:ℤ) - z.1.2.val

omit [AddCommGroup C] in
lemma height_pure :
    PureExponent (endLayout M a b C) (height M) (Fintype.card C + Fintype.card C) := by
  have l : (endLayout M a b C).At a (fun z => (z.1.1.val:ℤ)) :=
    fun _ _ e => congrArg (fun i : Index C => (i.val:ℤ)) (e.1.1 rfl)
  have r : (endLayout M a b C).At b (fun z => (z.1.2.val:ℤ)) :=
    fun _ _ e => congrArg (fun i : Index C => (i.val:ℤ)) (e.1.2 rfl)
  apply PureExponent.sub (PureExponent.site l _) (PureExponent.site r _)
  · intro z; rw [abs_of_nonneg (by positivity)]; exact_mod_cast z.1.1.isLt.le
  intro z; rw [abs_of_nonneg (by positivity)]; exact_mod_cast z.1.2.isLt.le

variable [Fintype D] (H : Triangles K C)

def endpoints (z : EndIndex M C) : K :=
  ∑ d, if M.word d = z.2 then H.entry (t d) z.1.1 z.1.2 else 0

lemma basis_change : ((holder M a b t).obj K).Res
    (tensorObj (endLayout M a b C) (endpoints M t H)) := by
  let L := (holder M a b t).lay.prod (endLayout M a b C)
  have left : L.At a (fun z => H.left z.1.1.1 z.2.1.1) :=
    fun _ _ h => congrArg₂ H.left (h.1.1.1 rfl) (h.2.1.1 rfl)
  have right : L.At b (fun z => H.right z.1.1.2 z.2.1.2) :=
    fun _ _ h => congrArg₂ H.right (h.1.1.2 rfl) (h.2.1.2 rfl)
  have old : L.Local M.lay (fun z => z.1.2) := fun _ _ _ h => h.1.2
  have new : L.Local M.lay (fun z => z.2.2) := fun _ _ _ h => h.2.2
  let := Fintype.ofFinite (holder M a b t).X
  apply Obj.res_obj.mpr
  change (holder M a b t).lay.Res ((holder M a b t).indicator K)
    (endLayout M a b C) (endpoints M t H)
  rw [Layout.res_iff]
  refine ⟨_,(left.pure.mul right.pure).mul (Layout.pure_eq old new),?_⟩
  intro z
  rw [Ket.sum,Fintype.sum_prod_type,Finset.sum_comm]
  unfold endpoints
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : M.word d = z.2
  · simp [holder,h,H.sum]
  simp [holder,h]

lemma height_ne (z : EndIndex M C) (nz : endpoints M t H z ≠ 0) :
    0 ≤ height M z := by
  by_contra! v
  have e : z.1.1 < z.1.2 := by
    change z.1.1.val < z.1.2.val
    exact_mod_cast sub_neg.mp v
  apply nz
  simp [endpoints,H.zero _ _ _ e]

def diagonal := slice (height M) (endpoints M t H)

lemma trim [Infinite K] (p : Price K E) :
    p (tensorObj (endLayout M a b C) (diagonal M t H)) ≤ p ((holder M a b t).obj K) :=
  (slice_price p _ (height_pure M a b) (height_ne M t H)).trans
    (p.res (basis_change M a b t H))

lemma diagonal_indices {z : EndIndex M C} (nz : diagonal M t H z ≠ 0) :
    z.1.1 = z.1.2 := by
  by_contra e
  have h : height M z ≠ 0 := by
    intro q
    exact e (Fin.ext (by exact_mod_cast sub_eq_zero.mp q))
  exact nz (if_neg h)

lemma diagonal_value (i : Index C) (x : D) :
    diagonal M t H ((i,i),M.word x) = H.entry (t x) i i := by
  simp [diagonal,slice,height,endpoints,M.inj.eq_iff]

lemma diagonal_off {z : EndIndex M C} (no : z.2 ∉ Set.range M.word) :
    diagonal M t H z = 0 := by
  have e (x) : M.word x ≠ z.2 := fun h => no ⟨x,h⟩
  simp [diagonal,slice,endpoints,e]

end AtgCheck.Abelian
