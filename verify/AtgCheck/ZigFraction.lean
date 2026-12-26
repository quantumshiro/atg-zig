import AtgCheck.ZigScalarBounds
import AtgCheck.ZigRationalKernel
import Mathlib.Data.Rat.Lemmas

/-! Canonical signed pairs. The intended numerator and positive
denominator are those of Lean's reduced rational number. -/
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}

def pair (q : ℚ) : Pair := (q.num,(q.den : ℤ))
def Representable (q : ℚ) : Prop :=
  SignedFits 128 q.num ∧ SignedFits 128 (q.den : ℤ)

instance decRepresentable (q : ℚ) : Decidable (Representable q) := by
  unfold Representable SignedFits
  infer_instance

def result (q : ℚ) : Result Pair :=
  if Representable q then .ok (pair q) else .error (.err .overflow)

def fraction (n d : ℤ) : Result Pair :=
  if d = 0 then .error (.err .divisionByZero) else result (Rat.divInt n d)

lemma success (q : ℚ) (z : Pair) :
    result q = .ok z ↔ Representable q ∧ z = pair q := by
  by_cases e : Representable q <;> simp [result,e,eq_comm]

lemma zero : result 0 = .ok (0,1) := by
  rw [result,if_pos (by decide)]
  rfl

def divisor (n d : ℤ) : ℤ :=
  if d < 0 then -((Int.gcd n d : ℕ) : ℤ) else (Int.gcd n d : ℤ)

theorem divisor_ne (hd : d ≠ 0) (n : ℤ) : divisor n d ≠ 0 := by
  have h := Int.gcd_pos_of_ne_zero_left n hd
  rw [Int.gcd_comm] at h
  unfold divisor
  split <;> omega

theorem gcd_safe (hd : Safe 256 d) (hd0 : d ≠ 0) (n : ℤ) :
    Safe 256 (Int.gcd n d : ℤ) := by
  rw [Safe,Int.natAbs_natCast,Int.gcd_comm,Int.gcd_def]
  exact (Nat.gcd_le_left _ (Int.natAbs_pos.mpr hd0)).trans_lt hd

theorem numerator (hd : d ≠ 0) (n : ℤ) :
    n.tdiv (divisor n d) = (Rat.divInt n d).num := by
  rw [Rat.num_divInt,divisor,Int.gcd_comm n d]
  by_cases h : d < 0
  · rw [if_pos h,Int.sign_eq_neg_one_of_neg h,neg_one_mul,Int.tdiv_neg,
      ← Int.neg_tdiv,Int.tdiv_eq_ediv_of_dvd (dvd_neg.mpr (Int.gcd_dvd_right d n))]
  rw [if_neg h,Int.sign_eq_one_of_pos (by omega),one_mul,
    Int.tdiv_eq_ediv_of_dvd (Int.gcd_dvd_right d n)]

theorem denominator (hd : d ≠ 0) (n : ℤ) :
    d.tdiv (divisor n d) = ((Rat.divInt n d).den : ℤ) := by
  rw [Rat.den_divInt,if_neg hd,Int.natCast_ediv,
    ← Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _),divisor,Int.gcd_comm n d]
  by_cases h : d < 0
  · rw [if_pos h,Int.ofNat_natAbs_of_nonpos h.le,Int.tdiv_neg,Int.neg_tdiv]
  rw [if_neg h,Int.natAbs_of_nonneg (le_of_not_gt h)]

end Fraction
end AtgCheck.Zig.Scalar
