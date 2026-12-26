import AtgCheck.AppOrdinal
import AtgCheck.AppAbelian
import AtgCheck.AppSupport
import Mathlib.Data.ZMod.Basic

/-! Computable certificates for finite abelian codes. The integer
procedures here reduce in the Lean kernel. They are proved equal
to the group-theoretic quantities in Appendix A. -/
namespace AtgCheck.Abelian
open Finset

variable {I C : Type} [Fintype I] [AddCommGroup C] [Fintype C]
  {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] (f : ∀ i, C →+ A i)

def zeroRows (S : Finset I) :=
  univ.filter fun c => ∀ i ∈ S, f i c = 0

def projCount (S : Finset I) := Fintype.card C / (zeroRows f S).card

def increments (S : Finset I) (i : I) := (zeroRows f S).image (f i)

def packed (S : Finset I) (i : I) (key : A i → ℕ) (x : A i) :=
  ((increments f S i).filter fun y => key (x+y) < key x).card

section
open scoped Classical

omit [Fintype I] [∀ i, Fintype (A i)] in
lemma zero_card (S : Finset I) :
    (zeroRows f S).card = Nat.card (proj f S).ker := by
  have eq : (↑(zeroRows f S) : Set C) = (proj f S).ker := by
    ext c
    change c ∈ zeroRows f S ↔ c ∈ (proj f S).ker
    simp only [zeroRows,ker_eq,mem_filter,mem_univ,true_and]
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  exact congrArg (fun s : Set C => Nat.card s) eq

omit [Fintype I] [∀ i, Fintype (A i)] in
lemma proj_count (S : Finset I) :
    projCount f S = size f S := by
  rw [projCount,zero_card,← Nat.card_eq_fintype_card,← card_map (proj f S),Nat.mul_div_cancel _ Nat.card_pos]
  rfl

omit [Fintype I] [∀ i, Fintype (A i)] in
lemma increment_mem {S : Finset I} {i : I} {a : A i} :
    a ∈ increments f S i ↔ a ∈ Increment f S i := by
  rw [inc_iff]
  simp only [increments,zeroRows,ker_eq,mem_image,mem_filter,mem_univ,true_and]

omit [Fintype I] [∀ i, Fintype (A i)] in
lemma increment_count (S : Finset I) (i : I) :
    (increments f S i).card = Nat.card (Increment f S i) := by
  have eq : (↑(increments f S i) : Set (A i)) = Increment f S i := by
    ext
    exact increment_mem _
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  exact congrArg (fun s : Set (A i) => Nat.card s) eq

omit [Fintype I] in
lemma packed_number (S : Finset I) (i : I) (key : A i → ℕ) (x : A i) :
    packed f S i key x = (number (Increment f S i) key x).val := by
  let R := (increments f S i).filter fun y => key (x+y) < key x
  have h : earlier (Increment f S i) key x = R.image (x + ·) := by
    ext y
    simp only [earlier,fiber,R,mem_filter,mem_image,increment_mem,mem_univ,true_and]
    constructor
    · exact fun e => ⟨y-x,by simpa using e,by simp⟩
    rintro ⟨z,e,rfl⟩
    exact ⟨by simpa using e.1,e.2⟩
  change R.card = (earlier _ _ _).card
  rw [h,card_image_of_injective _ (add_right_injective _)]

theorem packed_rank [d : DecidableEq I] (K : Type) [Field K] (sep : Separates f)
    (z : ∀ i, A i) (S : Finset I) :
    (flattening f z K S).rank = projCount f S * projCount f Sᶜ / Fintype.card C := by
  cases Subsingleton.elim (fun a b : I => Classical.propDecidable (a=b)) d
  rw [flattening,cut_rank K f sep,proj_count,proj_count,Nat.card_eq_fintype_card]

end
end AtgCheck.Abelian
