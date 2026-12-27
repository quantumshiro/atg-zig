import AtgCheck.TaskPorts

/-! Exact permutation calls used by §§11 and 13. An output names
its input address, so the direction matters for nonsymmetric cycles. -/
noncomputable section
namespace AtgCheck.Tag
open Finset
open scoped Classical
variable {I W : Type}

def Valid (a : I → I) (x y : I → W) : Prop :=
  Function.Bijective a ∧ ∀ i, y i = x (a i)

def Switch [Zero W] (enabled : Bool) (a : I → I) (x y : I → W) : Prop :=
  if enabled then Valid a x y else a = id ∧ x = 0 ∧ y = 0

def entry (a : I → I) (x y : I → W) : ℤ := if Valid a x y then 1 else 0

variable {a b : I → I} {x y z : I → W}

lemma Valid.eq (h : Valid a x y) : y = x ∘ a := funext h.2
theorem Valid.comp (h : Valid a x y) (q : Valid b y z) : Valid (a ∘ b) x z :=
  ⟨h.1.comp q.1,fun i => (q.2 i).trans (h.2 (b i))⟩

theorem Valid.inverse (h : Valid a x y) : Valid (Equiv.ofBijective a h.1).symm y x := by
  let e := Equiv.ofBijective a h.1
  refine ⟨e.symm.bijective,fun i => ?_⟩
  exact ((h.2 _).trans (congrArg x (e.apply_symm_apply i))).symm

lemma Switch.valid [Zero W] {f} (h : Switch f a x y) : Valid a x y := by
  cases f
  · obtain ⟨rfl,rfl,rfl⟩ : a=id ∧ x=0 ∧ y=0 := h
    exact ⟨Function.bijective_id,fun _ => rfl⟩
  exact h

theorem contraction [Fintype I] [Fintype W] (a : I → I)
    (x : I → W) (f : (I → W) → ℤ) :
    ∑ y, entry a x y * f y = if Function.Bijective a then f (x ∘ a) else 0 := by
  by_cases h : Function.Bijective a
  · rw [if_pos h,Fintype.sum_eq_single (x ∘ a)]
    · rw [entry, if_pos (show Valid a x (x ∘ a) from ⟨h,fun _ => rfl⟩),one_mul]
    intro y ne
    rw [entry,if_neg (fun w => ne w.eq),zero_mul]
  rw [if_neg h]
  exact sum_eq_zero fun _ _ => by rw [entry,if_neg (fun w => h w.1),zero_mul]

end AtgCheck.Tag
