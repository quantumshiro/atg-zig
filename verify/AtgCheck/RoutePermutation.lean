import AtgCheck.RouteDigits

/-! Reduction within a single carry interval. These permutations
work for all counters, including the negative counters of phase A. -/
noncomputable section
namespace AtgCheck.Route.Radix
open scoped Classical
open Finset
variable {D : Radix} (a x y : D.Label) (z w : Fin D.u) (l k : ℤ)

def lo : ℤ := if integer z < integer a.1 then 0 else integer a.1
def hi : ℤ := if integer z < integer a.1 then integer a.1 else D.u

def Inside (i : ℤ) : Prop := lo a z ≤ i ∧ i < hi a z

lemma inside : Inside a z (integer z) := by
  have := range z
  unfold Inside lo hi
  split <;> omega

lemma contained {i : ℤ} (h : Inside a z i) : 0 ≤ i ∧ i < D.u := by
  have := range a.1
  unfold Inside lo hi at h
  split at h <;> omega

lemma side_eq (h : Inside a z (integer w)) :
    (integer w < integer a.1 ↔ integer z < integer a.1) := by
  unfold Inside lo hi at h
  split at h <;> omega

lemma side_agreement (h : Inside a z (integer w)) :
    lo a w = lo a z ∧ hi a w = hi a z ∧ carry a w = carry a z := by
  simp [lo,hi,carry,side_eq a z w h]

lemma width_pos : 0 < hi a z - lo a z := by
  obtain ⟨l,h⟩ := inside a z
  omega

def spin := lo a z + (integer z - lo a z + k) % (hi a z - lo a z)

lemma spin_inside : Inside a z (spin a z k) := by
  have pos := width_pos a z
  have low := Int.emod_nonneg (integer z - lo a z + k) pos.ne'
  have high := Int.emod_lt_of_pos (integer z - lo a z + k) pos
  unfold Inside spin
  omega

def roll := digit (spin a z k) (contained a z (spin_inside a z k))

@[simp] lemma val_roll : integer (roll a z k) = spin a z k := val_digit _ _

lemma roll_inside : Inside a z (integer (roll a z k)) := by
  rw [val_roll]
  exact spin_inside a z k

lemma no_wrap (h : Inside a z (integer z+k)) :
    integer (roll a z k) = integer z + k := by
  rw [val_roll,spin,Int.emod_eq_of_lt]
  · ring
  · unfold Inside at h
    omega
  unfold Inside at h
  omega

@[simp] lemma roll_zero : roll a z 0 = z := by
  apply eq
  simpa using no_wrap a z 0 (by simpa using inside a z)

lemma roll_twice : roll a (roll a z l) k = roll a z (l+k) := by
  obtain ⟨lower,upper,_⟩ := side_agreement a z _ (roll_inside a z l)
  apply eq
  rw [val_roll,val_roll,spin,lower,upper,val_roll,spin,spin,add_sub_cancel_left,
    Int.emod_add_emod,add_assoc]

lemma carry_roll : carry a (roll a z k) = carry a z :=
  (side_agreement a z _ (roll_inside a z k)).2.2

lemma second_roll (d : Fin D.v) : second a (roll a z k) d = second a z d := by
  unfold second change
  congr 2
  exact carry_roll a z k

/-- Physical digit z of (17.9) and its companion v, unchanged. -/
def encode (a : D.Label) (l : ℤ) (x : D.Label) : D.Label :=
  (roll a (shifted a x) (l * integer (translation a x).2), x.2)

def decode (a : D.Label) (l : ℤ) (p : D.Label) : D.Label :=
  (minus (roll a p.1 (-(l*integer (second a p.1 p.2)))) (integer a.1)
    ⟨(range _).1,(range _).2.le⟩,p.2)

@[simp] theorem decode_encode : decode a l (encode a l x) = x := by
  simp only [decode,encode,second_roll,translation,roll_twice,add_neg_cancel,roll_zero]
  exact Prod.ext (minus_plus _ _ _) rfl

@[simp] theorem encode_decode : encode a l (decode a l x) = x := by
  simp only [encode,translation,decode,shifted,plus_minus,second_roll,roll_twice,
    neg_add_cancel,roll_zero]

def shuffle (a : D.Label) (l : ℤ) : D.Label ≃ D.Label where
  toFun := encode a l
  invFun := decode a l
  left_inv x := decode_encode a x l
  right_inv x := encode_decode a x l

lemma carry_encoded : carry a (encode a l x).1 = carry a (shifted a x) :=
  carry_roll ..

def gamma (a : D.Label) (l : ℤ) (x : D.Label) : ℤ :=
  -2 * integer (translation a x).2 * integer (encode a l x).1 +
    l * integer (translation a x).2 ^ 2 +
    2 * integer x.2 * (integer (shifted a x) - integer x.1)

end AtgCheck.Route.Radix
