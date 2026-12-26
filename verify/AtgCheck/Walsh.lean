import AtgCheck.BiasBound

/-! Real characters on binary vectors, indexed by bit masks. -/
noncomputable section
namespace AtgCheck.Walsh
open Finset
open scoped BigOperators Classical
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

abbrev Bits (I : Type) := I → ZMod 2
abbrev Mask (I : Type) := {v : Bits I // v ≠ 0}

def sign (z : ZMod 2) : ℝ := if z=0 then 1 else -1
def dot (x y : Bits I) := ∑ i, x i*y i
def wave (x y : Bits I) := sign (dot x y)
def nonconstant (i : Mask I) := wave i.val

theorem sign_values (z) : sign z = 1 ∨ sign z = -1 := by
  unfold sign
  split <;> simp

theorem sign_plus (x y) : sign (x+y) = sign x*sign y := by
  have h : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide
  rcases h x with rfl|rfl <;> rcases h y with rfl|rfl <;>
    simp [sign,show (1:ZMod 2)+1=0 by decide]

theorem plus (x y z : Bits I) : wave x (y+z) = wave x y * wave x z := by
  simp only [wave,dot,Pi.add_apply,mul_add,sum_add_distrib,sign_plus]

theorem comm (x y : Bits I) : wave x y = wave y x := by simp [wave,dot,mul_comm]

theorem add_mask (x y z : Bits I) : wave (x+y) z = wave x z * wave y z := by
  rw [comm,plus,comm z x,comm z y]

@[simp] theorem zero (x : Bits I) : wave (0:Bits I) x = 1 := by simp [wave,sign,dot]

theorem rank_one (i : I) (x : Bits I) :
    dot x (Pi.single i 1) = x i := by
  simp [dot,Pi.single_apply]

theorem opposite {b : Bits I} (h : b ≠ 0) : ∃ y, wave b y = -1 := by
  obtain ⟨i,u⟩ := Function.ne_iff.mp h
  change b i ≠ 0 at u
  exact ⟨Pi.single i 1,by rw [wave,rank_one,sign,if_neg u]⟩

theorem orthogonal {b : Bits I} (h : b ≠ 0) : (𝔼 y, wave b y) = 0 := by
  obtain ⟨x,hx⟩ := opposite h
  have e : (𝔼 y, wave b (x+y)) = 𝔼 y, wave b y :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  simp only [plus,hx,← mul_expect] at e
  linarith

omit [Fintype I] in
theorem twice (x : Bits I) : x+x=0 := by
  ext i
  change x i+x i=0
  rw [← two_mul,show (2:ZMod 2) = 0 from by decide,zero_mul]

omit [Fintype I] in
theorem diff {x y : Bits I} : x+y=0 ↔ x=y := by
  constructor
  · intro h
    have := congrArg (fun z => z+y) h
    simpa only [add_assoc,twice,add_zero,zero_add] using this
  · rintro rfl;exact twice _

theorem inner (x y : Bits I) :
    (𝔼 z, wave x z*wave y z) = if x=y then 1 else 0 := by
  simp only [← add_mask]
  by_cases h : x=y
  · simp [h,twice]
  rw [orthogonal (mt diff.mp h),if_neg h]

theorem signs : Bias.Signs (nonconstant (I:=I)) := fun _ _ => sign_values _
theorem balanced : Bias.Unbiased (nonconstant (I:=I)) := fun b => orthogonal b.property

theorem sample {r : ℕ} (hr : 2≤r) :
    ∃ l, List.length l = Bias.count r (Fintype.card I) ∧ Bias.Good r (nonconstant (I:=I)) l := by
  refine Bias.list hr ?_ signs balanced
  exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq
    (by simp [Bits,ZMod.card])

end AtgCheck.Walsh
