import AtgCheck.RouteDecode

/-! The scalar permutation used in Section 17.3. Arithmetic on the
displacements and Laurent exponents is integer arithmetic. The raw
finite labels and translated labels stay in the same product basis. -/
noncomputable section
namespace AtgCheck.Route
open scoped Classical
open Finset

/-- U first digits, H high bins, and W low digits per bin. Thus V=HW. -/
structure Radix where
  u : ℕ
  h : ℕ
  w : ℕ
  hu : 0 < u
  hh : 0 < h
  hw : 0 < w

namespace Radix
variable (D : Radix)

def v := D.h * D.w
def order := D.u * D.v
lemma hv : 0 < D.v := Nat.mul_pos D.hh D.hw
lemma positive : 0 < D.order := Nat.mul_pos D.hu D.hv

abbrev Label := Fin D.u × Fin D.v

def integer {n : ℕ} (x : Fin n) : ℤ := x.val

lemma range {n : ℕ} (x : Fin n) : 0 ≤ integer x ∧ integer x < n := by
  unfold integer
  omega

lemma eq {n : ℕ} {x y : Fin n} (h : integer x = integer y) : x = y := by
  unfold integer at h
  omega

def digit (z : ℤ) {n : ℕ} (h : 0 ≤ z ∧ z < n) : Fin n :=
  ⟨z.toNat,by omega⟩

@[simp] lemma val_digit (z : ℤ) {n : ℕ} (h : 0 ≤ z ∧ z < n) :
    integer (digit z h) = z := by
  unfold integer digit
  simp [h.1]

/-- Unsigned shift by an integer in [0,n]. -/
def plus {n : ℕ} (x : Fin n) (a : ℤ) (ha : 0 ≤ a ∧ a ≤ n) : Fin n :=
  digit (if integer x + a < n then integer x + a else integer x + a - n) (by
    have := range x
    split <;> omega)

def minus {n : ℕ} (y : Fin n) (a : ℤ) (ha : 0 ≤ a ∧ a ≤ n) : Fin n :=
  digit (if integer y < a then integer y - a + n else integer y - a) (by
    have := range y
    split <;> omega)

lemma minus_plus {n : ℕ} (x : Fin n) (a : ℤ) (ha : 0 ≤ a ∧ a ≤ n) :
    minus (plus x a ha) a ha = x := by
  apply eq
  simp only [minus,plus,val_digit]
  have := range x
  split_ifs <;> omega

lemma plus_minus {n : ℕ} (x : Fin n) (a : ℤ) (ha : 0 ≤ a ∧ a ≤ n) :
    plus (minus x a ha) a ha = x := by
  apply eq
  simp only [minus,plus,val_digit]
  have := range x
  split_ifs <;> omega

lemma plus_zero {n : ℕ} (x : Fin n) (h : (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ n) : plus x 0 h = x := by
  apply eq
  simp [plus,(range x).2]

variable {D}
variable (a x y : D.Label)

def shifted := plus x.1 (integer a.1) ⟨(range _).1,(range _).2.le⟩
def carry (z : Fin D.u) : ℤ := if integer z < integer a.1 then 1 else 0
def change (z : Fin D.u) := integer a.2 + carry a z
lemma change_range (z : Fin D.u) : 0 ≤ change a z ∧ change a z ≤ D.v := by
  have := range a.2
  unfold change carry
  split <;> omega

def second (z : Fin D.u) (k : Fin D.v) :=
  plus k (change a z) (change_range a z)
def translation : D.Label := (shifted a x,second a (shifted a x) x.2)

/-- The carry and the displacement in (17.8) can be recovered entirely
from the translated first digit. -/
lemma first_carry :
    carry a (shifted a x) = if integer x.1 + integer a.1 < D.u then 0 else 1 := by
  simp only [carry,shifted,plus,val_digit]
  have := range x.1
  split_ifs <;> omega

lemma first_difference :
    integer (shifted a x) - integer x.1 =
      integer a.1 - D.u * carry a (shifted a x) := by
  rw [first_carry]
  simp only [shifted,plus,val_digit]
  split <;> ring

lemma second_difference :
    integer (translation a x).2 - integer x.2 = change a (shifted a x) -
      D.v * (if integer x.2 + change a (shifted a x) < D.v then 0 else 1) := by
  simp only [translation,second,plus,val_digit]
  split <;> ring

lemma shifted_inj (h : shifted a x = shifted a y) : x.1 = y.1 := by
  have p := congrArg (fun z : Fin D.u => minus z (integer a.1)
    ⟨(range _).1,(range _).2.le⟩) h
  simpa only [shifted,minus_plus] using p

def value : ℤ := integer a.1 + D.u * integer a.2

lemma value_range : 0 ≤ value a ∧ value a < D.order := by
  have hu : (0:ℤ) < D.u := by exact_mod_cast D.hu
  have hi : integer a.2 + 1 ≤ D.v := by have := range a.2;omega
  unfold value order
  push_cast
  exact ⟨add_nonneg (range _).1 (mul_nonneg hu.le (range _).1),
    by linarith only [(range a.1).2,mul_le_mul_of_nonneg_left hi hu.le]⟩

/-- Translation is addition in the entire cyclic group, with all
carries, including the simultaneous carry into and out of digit two. -/
theorem cyclic : value (translation a x) = (value x + value a) % D.order := by
  have step : value x + value a = value (translation a x) + (D.order : ℤ) *
      (if integer x.2 + change a (shifted a x) < D.v then 0 else 1) := by
    have low := first_difference a x
    have high := second_difference a x
    change integer x.1 + D.u * integer x.2 + (integer a.1 + D.u * integer a.2) =
      integer (shifted a x) + D.u * integer (translation a x).2 + _
    rw [order,Nat.cast_mul]
    unfold change at high ⊢
    linarith only [low,congrArg (fun i : ℤ => (D.u:ℤ)*i) high]
  rw [step,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (value_range _).1 (value_range _).2]

end Radix
end AtgCheck.Route
