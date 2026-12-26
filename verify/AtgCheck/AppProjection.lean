import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Transcendence.Tensor.Price
/-! Appendix A, projections of finite group codes.
The domain is an arbitrary finite abelian code group with coordinate
homomorphisms. This also supports repeated coordinates and different
alphabet types. The separation condition makes it a subgroup code. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Finset
variable {C I : Type} {A : I → Type} [AddCommGroup C] [∀ i, AddCommGroup (A i)]

variable (f : ∀ i, C →+ A i)

def Separates : Prop := Function.Injective (fun c i => f i c)

def proj (S : Finset I) : C →+ (∀ j : S, A j.val) where
  toFun c j := f j.val c
  map_zero' := funext fun _ => map_zero _
  map_add' c d := funext fun _ => map_add _ c d

lemma proj_eq {S : Finset I} {x y : C} :
    proj f S x = proj f S y ↔ ∀ j ∈ S, f j x = f j y := by
  constructor
  · exact fun h j hj => congrFun h ⟨j,hj⟩
  exact fun h => funext fun i => h i.val i.prop

lemma ker_eq {S : Finset I} {x : C} :
    x ∈ (proj f S).ker ↔ ∀ j ∈ S, f j x = 0 := by
  rw [AddMonoidHom.mem_ker, ← map_zero (proj f S), proj_eq]
  simp

abbrev visible (S : Finset I) := (proj f S).range

def size (S : Finset I) := Nat.card (visible f S)

abbrev localMap (S : Finset I) (j : I) := (f j).domRestrict (proj f S).ker
abbrev Increment (S : Finset I) (j : I) : AddSubgroup (A j) := (localMap f S j).range

lemma inc_iff {S : Finset I} {j : I} {a : A j} :
    a ∈ Increment f S j ↔ ∃ x : C, x ∈ (proj f S).ker ∧ f j x = a := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,x.prop,rfl⟩
  rintro ⟨x,h,rfl⟩
  exact ⟨⟨x,h⟩,rfl⟩

lemma inc_antitone {S T : Finset I} (st : S ⊆ T) (j : I) :
    Increment f T j ≤ Increment f S j := by
  intro a ha
  obtain ⟨x,h,e⟩ := (inc_iff f).mp ha
  exact (inc_iff f).mpr ⟨x,(ker_eq f).mpr (fun i hi => (ker_eq f).mp h i (st hi)),e⟩

lemma ker_insert (S : Finset I) (j : I) :
    Nat.card (proj f (insert j S)).ker = Nat.card (localMap f S j).ker := by
  let lift (x : (proj f (insert j S)).ker) : (localMap f S j).ker :=
    ⟨⟨x.val,(ker_eq f).mpr fun i hi => (ker_eq f).mp x.prop i (mem_insert_of_mem hi)⟩,
     (ker_eq f).mp x.prop j (mem_insert_self ..)⟩
  let drop (x : (localMap f S j).ker) : (proj f (insert j S)).ker :=
    ⟨x.val.val,(ker_eq f).mpr (by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact x.prop
      exact (ker_eq f).mp x.val.prop i h)⟩
  exact Nat.card_congr ⟨lift,drop,fun _ => rfl,fun _ => rfl⟩

lemma card_map {G H : Type} [AddCommGroup G] [AddCommGroup H] (u : G →+ H) :
    Nat.card u.range * Nat.card u.ker = Nat.card G := by
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange u).toEquiv]
  exact u.ker.index_mul_card

variable [Finite C]

lemma size_pos (S : Finset I) : 0 < size f S := by
  let : Finite (visible f S) := Finite.of_surjective _
    (AddMonoidHom.rangeRestrict_surjective (proj f S))
  exact Nat.card_pos

lemma inc_finite (S : Finset I) (j : I) : Finite (Increment f S j) :=
  Finite.of_surjective _ (AddMonoidHom.rangeRestrict_surjective (localMap f S j))

lemma size_empty : size f ∅ = 1 := by
  have e : (proj f ∅).ker = ⊤ := by ext x; rw [ker_eq]; simp
  have a := card_map (proj f ∅)
  rw [e,AddSubgroup.card_top] at a
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (a.trans (one_mul _).symm)

omit [Finite C] in
lemma size_full [Fintype I] (sep : Separates f) : size f univ = Nat.card C := by
  have inj : Function.Injective (proj f univ) :=
    fun _ _ h => sep (funext fun j => (proj_eq f).mp h j (mem_univ _))
  exact (Nat.card_congr (Equiv.ofInjective (proj f univ) inj)).symm

lemma size_insert (S : Finset I) (j : I) :
    size f (insert j S) = size f S * Nat.card (Increment f S j) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (proj f (insert j S)).ker))
  calc
    _ = Nat.card C := card_map _
    _ = size f S * Nat.card (proj f S).ker := (card_map _).symm
    _ = _ := by rw [mul_assoc,ker_insert,show Increment f S j = (localMap f S j).range from rfl,card_map]

end AtgCheck.Abelian
