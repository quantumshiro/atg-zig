import AtgCheck.PlaneBorrow

/-! The sign is the sign of the last occupied exponent. After aligning
with it, the previous nonzero exponent determines the borrow. -/
namespace AtgCheck.Planes
open Finset
variable {h j i k n x : ℕ}
variable {d : ℕ → ℤ}

lemma small (hd : Regular d) (n) : |value d n| < (2:ℤ)^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have p : 0≤(2:ℤ)^n := by positivity
    rw [value,sum_range_succ,pow_succ]
    rw [value,abs_lt] at ih
    rw [abs_lt]
    constructor <;> linarith only [ih,mul_le_mul_of_nonneg_left (hd n).1 p,
      mul_le_mul_of_nonneg_left (hd n).2 p]

lemma last (hd : Regular d) (top : d n ≠ 0) :
    (value d (n+1)).sign = d n := by
  have e := abs_lt.mp (small hd n)
  have h := hd n
  rw [value,sum_range_succ]
  rw [value] at e
  rcases (show d n = -1 ∨ d n = 1 by omega) with z|z <;> rw [z] <;>
    simp only [mul_neg,mul_one]
  · exact Int.sign_eq_neg_one_of_neg (by linarith)
  · exact Int.sign_eq_one_of_pos (by linarith)

def aligned (d : ℕ → ℤ) (sgn : ℤ) (i) := sgn*d i

lemma Regular.aligned (hd : Regular d) (z : ℤ) :
    Regular (Planes.aligned d z.sign) := by
  intro i
  unfold Planes.aligned
  have h := hd i
  rcases Int.sign_trichotomy z with v|v|v <;>
    rw [v] <;> simp <;> omega

lemma orientation (d : ℕ → ℤ) (n) :
    value (aligned d (value d n).sign) n = (value d n).natAbs := by
  rw [← Int.sign_mul_self]
  rw [value,value,mul_sum]
  exact sum_congr rfl fun i _ => by rw [aligned]; ring

def lookup (d : ℕ → ℤ) (sign : ℤ) (i) :=
  sign*((bit (aligned d sign) i).toNat:ℤ)

theorem read (hd : Regular d) (top : d n ≠ 0) (le : i ≤ n) :
    signed (value d (n+1)) i = lookup d (d n) i := by
  let z := value d (n+1)
  have h := orientation d (n+1)
  have p : 0≤value (aligned d z.sign) (n+1) := by unfold z; rw [h]; positivity
  have q := from_signed (hd.aligned z) p i (by omega)
  rw [h,Int.natAbs_natCast] at q
  rw [signed,q]
  exact congrArg (fun s => lookup d s i) (last hd top)

end AtgCheck.Planes
