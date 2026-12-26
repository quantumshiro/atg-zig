import AtgCheck.AppScoredMinkowski
import Mathlib.LinearAlgebra.Matrix.Block

/-! Laplace expansion along a selected subset of identity columns.
Index the residual minor by the rows that were not selected. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

lemma sorted_picks (s : Row I) (h : hammingWeight s = Fintype.card J) :
    ∃ e : J → I, Picks e s ∧ StrictMono e := by
  let f : J ≃o {i // s i = 1} := (Fintype.orderIsoFinOfCardEq J rfl).symm.trans
    (Fintype.orderIsoFinOfCardEq _ ((occupied s).trans h))
  refine ⟨fun j => (f j).val,⟨Subtype.val_injective.comp f.injective,fun i => ?_⟩,
    fun _ _ l => f.strictMono l⟩
  exact ⟨fun hi => ⟨f.symm ⟨i,hi⟩,by simp⟩,by rintro ⟨j,rfl⟩; exact (f j).prop⟩

abbrev Rest (u : Row I) := {i // ¬ u i = 1}

def augment (A : Matrix I I K) : Columns K (Twice I) I :=
  both (fun i j => if j = i then 1 else 0) (fun i j => A j i)

def remainders (A : Matrix I I K) (u : Row I) : Columns K I (Rest u) :=
  fun j i => A i.val j

def staircase (u : Row I) := upper fun i j => (1 - u i) * u j

def insertId (u : Row I) (e : Rest u → I) (i : I) : Twice I :=
  if g : u i = 1 then toLex (false,i) else toLex (true,e ⟨i,g⟩)

variable {u s : Row I} {e : Rest u → I}

omit [LinearOrder I] [Fintype I] in
lemma insertId_picks (p : Picks e s) : Picks (insertId u e) (both u s) := by
  constructor
  · intro i j h
    by_cases x : u i = 1 <;> by_cases y : u j = 1 <;> simp [insertId,x,y] at h
    · exact h
    exact congrArg Subtype.val (p.inj h)
  rintro ⟨b,i⟩
  cases b
  · change u i = 1 ↔ ∃ j, insertId u e j = toLex (false,i)
    constructor
    · exact fun g => ⟨i,by simp [insertId,g]⟩
    rintro ⟨j,h⟩
    by_cases t : u j = 1 <;> simp [insertId,t] at h
    exact h ▸ t
  change s i = 1 ↔ ∃ j, insertId u e j = toLex (true,i)
  rw [p.hit]
  constructor
  · rintro ⟨⟨j,g⟩,rfl⟩
    exact ⟨j,by simp [insertId,g]⟩
  rintro ⟨j,h⟩
  by_cases t : u j = 1 <;> simp [insertId,t] at h
  exact ⟨⟨j,t⟩,h⟩

lemma insertId_sign (h : StrictMono e) : invs (insertId u e) = staircase u := by
  refine ExteriorCost.upper_congr fun i j l => ?_
  rcases ExteriorCost.cases_bit (u i) with x|x <;>
    rcases ExteriorCost.cases_bit (u j) with y|y <;>
    simp [insertId,revBit,x,y,Prod.Lex.toLex_lt_toLex,l.not_gt]
  exact (h (show (⟨i,by simp [x]⟩ : Rest u) < ⟨j,by simp [y]⟩ from l)).le

lemma insertId_det (A : Matrix I I K) (u : Row I) (e : Rest u → I) :
    (minor (augment A) (insertId u e)).det = (minor (remainders A u) e).det := by
  let M := minor (augment A) (insertId u e)
  have zero (i) (hi : ¬u i = 1) (j) (hj : u j = 1) : M i j = 0 := by
    have d : i ≠ j := fun g => hi (g.symm ▸ hj)
    simp [M,minor,augment,both,collect,insertId,hj,d]
  have one : M.toSquareBlockProp (fun i => u i = 1) = 1 := by
    ext i j
    simp [Matrix.toSquareBlockProp,Matrix.one_apply,M,minor,augment,both,collect,
      insertId,j.prop,Subtype.val_inj]
  have rem : M.toSquareBlockProp (fun i => ¬u i = 1) = minor (remainders A u) e := by
    ext i j
    simp [Matrix.toSquareBlockProp,M,minor,augment,both,collect,insertId,j.prop,remainders]
  rw [Matrix.twoBlockTriangular_det M _ zero,one,rem,Matrix.det_one,one_mul]

theorem laplace (A : Matrix I I K) (u s : Row I) :
    determinant (augment A) (both u s) = phase K (staircase u) * determinant (remainders A u) s := by
  by_cases c : hammingWeight s = Fintype.card (Rest u)
  · obtain ⟨e,p,h⟩ := sorted_picks s c
    rw [determinant_eq _ (insertId_picks p),insertId_sign h,insertId_det,determinant_sorted _ p h]
    rfl
  have z : determinant (remainders A u) s = 0 := not_ne_iff.mp fun h => c (determinant_size _ h)
  rw [z,mul_zero]
  apply not_ne_iff.mp
  intro h
  have eq := determinant_size _ h
  rw [hammingWeight,sum_lex,Fintype.sum_bool] at eq
  change hammingWeight s + hammingWeight u = Fintype.card I at eq
  apply c
  change hammingWeight s = Fintype.card {i // ¬u i = 1}
  rw [Fintype.card_subtype_compl,occupied]
  omega

end AtgCheck.Scored
