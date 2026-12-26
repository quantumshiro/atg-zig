import AtgCheck.FeedbackHalf

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Router
open Equiv

/-! Split by the first destination bit, preserving each count for
the remaining bits. No data fields occur in the planning maps. -/

open Binary

abbrev Slots (b U : ℕ) := Concentrator.Port b × Fin U

variable {n r U : ℕ} {X : Type}

def Balanced [Fintype X] (r U : ℕ) (f : X → Address n) :=
  ∀ d, Fintype.card {x // f x = d} = 2^r*U

def head (f : X → Address (n+1)) (x : X) := ((pack n).symm (f x)).1
def tail (f : X → Address (n+1)) (x : X) := ((pack n).symm (f x)).2

lemma whole (f : X → Address (n+1)) (x : X) :
    pack n (head f x,tail f x) = f x := (pack n).apply_symm_apply _

def splitFiber (f : X → Address (n+1)) (b : Bool) :
    {x // head f x = b} ≃ Σ y : Address n, {x // f x = pack n (b,y)} where
  toFun x := ⟨tail f x.1,x.1,(whole f x.1).symm.trans
    (congrArg (fun z => pack n (z,tail f x.1)) x.2)⟩
  invFun y := ⟨y.2.1,by rw [head,y.2.2,symm_apply_apply]⟩
  left_inv _ := rfl
  right_inv y := by
    rcases y with ⟨a,x,h⟩
    apply Sigma.ext
    · change tail f x = a
      rw [tail,h,symm_apply_apply]
    apply (Subtype.heq_iff_coe_eq _).mpr
    · rfl
    intro z
    change f z = pack n (b,tail f x) ↔ f z = pack n (b,a)
    rw [tail,h,symm_apply_apply]

lemma each [Fintype X] {f : X → Address (n+1)} (h : Balanced r U f) (b : Bool) :
    Fintype.card {x // head f x = b} = 2^(r+n)*U := by
  rw [Fintype.card_congr (splitFiber f b),Fintype.card_sigma]
  simp only [h _,sum_const,card_univ,smul_eq_mul,Address,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,pow_add]
  ring

def restrict {Y : Type} {f : X → Address (n+1)} (b : Bool)
    (e : {x // head f x = b} ≃ Y) (q : Address n) :
    {y // tail f (e.symm y).1 = q} ≃ {x // f x = pack n (b,q)} where
  toFun y := ⟨(e.symm y.1).1,(whole _ _).symm.trans
    (congrArg (pack n) (Prod.ext (e.symm y.1).2 y.2))⟩
  invFun x := by
    have he : head f x.1 = b := by rw [head,x.2,symm_apply_apply]
    exact ⟨e ⟨x.1,he⟩,by rw [symm_apply_apply];simp [tail,x.2]⟩
  left_inv y := Subtype.ext (e.apply_symm_apply _)
  right_inv x := by
    have he : head f x.1 = b := by rw [head,x.2,symm_apply_apply]
    exact Subtype.ext (congrArg (fun y : {x // head f x = b} => y.val)
      (e.symm_apply_apply ⟨x.1,he⟩))

namespace Balanced
variable {f : Slots (r+(n+1)) U → Address (n+1)} (h : Balanced r U f)

def selection (b : Bool) : Selection (2^((r+n)+1)) U (2^(r+n)) where
  row i := univ.filter (fun x => head f (i,x) = b)
  total := by
    have g := each h b
    rw [Fintype.card_subtype,card_filter,Fintype.sum_prod_type] at g
    simp only [card_filter]
    exact g

def split (b : Bool) : {x // head f x = b} ≃ Slots (r+n) U := by
  let e : {x // head f x = b} ≃ (h.selection b).Item :=
    { toFun := fun x => ⟨x.1.1,x.1.2,mem_filter.mpr ⟨mem_univ _,x.2⟩⟩
      invFun := fun i => ⟨(i.1,i.2.1),(mem_filter.mp i.2.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans (half (h.selection b) b)

def shorter (b : Bool) (x : Slots (r+n) U) := tail f ((h.split b).symm x).1

def subfiber (b : Bool) (q : Address n) :
    {x // h.shorter b x = q} ≃ {x // f x = pack n (b,q)} :=
  restrict b (h.split b) q

theorem sub (b : Bool) : Balanced r U (h.shorter b) :=
  fun q => (Fintype.card_congr (h.subfiber b q)).trans (h _)

end Balanced
end Router
end AtgCheck.Feedback
