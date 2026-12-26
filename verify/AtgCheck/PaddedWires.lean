import AtgCheck.PortFields

/-! Arbitrary copy paths, shared arguments and fixed-zero padding as
a single partial map. The input may include any fixed open parameters. -/
noncomputable section
namespace AtgCheck.Repack
open Finset
open scoped Classical
variable {I J K C R : Type}

structure Pad (I J : Type) where
  origin : J → Option I
  first : I → J
  cover : ∀ i, origin (first i) = some i

namespace Pad
variable (p : Pad I J) (q : Pad J K) [Zero C]

def push (x : I → C) (j : J) := ((p.origin j).map x).getD 0
def pull (y : J → C) := y ∘ p.first
def consistent (y : J → C) := ∀ j, p.push (p.pull y) j = y j

theorem back (x : I → C) : p.pull (p.push x) = x := by
  funext i
  simp [pull,push,p.cover]

theorem exact (x : I → C) : p.consistent (p.push x) := by simp [consistent,p.back]

theorem uniq {x y : I → C} : p.push x = p.push y ↔ x=y :=
  (Function.LeftInverse.injective (show Function.LeftInverse (p.pull (C:=C)) p.push from p.back)).eq_iff

def join : Pad I K where
  origin k := (q.origin k).bind p.origin
  first := q.first ∘ p.first
  cover i := by simp [q.cover,p.cover]

theorem composite (x : I → C) : (p.join q).push x = q.push (p.push x) := by
  funext k
  cases h : q.origin k <;> simp [join,push,h]

theorem valid_join (z : K → C) :
    (p.join q).consistent z ↔ q.consistent z ∧ p.consistent (q.pull z) := by
  unfold consistent
  simp only [← funext_iff,composite]
  change q.push (p.push (p.pull (q.pull z))) = z ↔ _
  constructor
  · intro h
    have e := congrArg q.pull h
    rw [q.back] at e
    exact ⟨e ▸ h,e⟩
  · rintro ⟨a,b⟩
    rw [b,a]

variable [Fintype I] [Fintype J] [Fintype C] [AddCommMonoid R]

theorem contraction [DecidableEq I] [DecidableEq J] (F : (I → C) → R) :
    (∑ y : J → C, if p.consistent y then F (p.pull y) else 0) = ∑ x, F x := by
  have image : univ.filter (p.consistent (C:=C)) = univ.image p.push := by
    ext y
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨_,h⟩
      exact ⟨p.pull y,mem_univ _,funext h⟩
    · rintro ⟨x,_,rfl⟩
      exact ⟨mem_univ _,p.exact x⟩
  have inj : Function.Injective (p.push (C:=C)) := fun _ _ h => (p.uniq).mp h
  rw [← sum_filter,image,sum_image inj.injOn]
  exact sum_congr rfl fun x _ => congrArg F (p.back x)

end Pad
end AtgCheck.Repack
