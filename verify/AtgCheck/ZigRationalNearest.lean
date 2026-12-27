import AtgCheck.ZigRationalToDyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Nearest integer with exact ties to even. The arithmetic proof
uses a nonnegative Euclidean remainder for negative numerators too.
No binary floating-point conversion is involved. -/
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}

def up (a b z : ℤ) : Prop := a > b ∨ (a = b ∧ z%2 ≠ 0)
instance decUp (a b z : ℤ) : Decidable (up a b z) := by unfold up; infer_instance

def bump (a b z : ℤ) : ℤ := z + if up a b z then 1 else 0
def nearest (n d : ℤ) : ℤ := bump (2 * (n%d)) d (n/d)
def scaled (q : ℚ) (bits : ℕ) := q.num * 2^bits
def roundedInt (q : ℚ) (bits : ℕ) := nearest (scaled q bits) q.den

def NearestEven (a : ℚ) (z : ℤ) : Prop :=
  |a-(z:ℚ)| ≤ 1/2 ∧ (|a-(z:ℚ)| = 1/2 → Even z)

theorem integer_error (n : ℤ) (hd : 0 < d) :
    |2*(n-nearest n d*d)| ≤ d ∧ (|2*(n-nearest n d*d)| = d → Even (nearest n d)) := by
  have hr := Int.emod_nonneg n hd.ne'
  have hl := Int.emod_lt_of_pos n hd
  have he : n - n / d * d = n % d := by
    rw [mul_comm]
    exact (Int.emod_def n d).symm
  unfold nearest bump
  by_cases h : up (2*(n%d)) d (n/d)
  · rw [if_pos h,add_mul,one_mul,← sub_sub,he,Int.even_iff]
    unfold up at h
    rw [abs_of_neg (by omega : 2*(n%d-d) < 0)]
    omega
  rw [if_neg h,add_zero,he,Int.even_iff]
  unfold up at h
  rw [abs_of_nonneg (by omega : 0 ≤ 2*(n%d))]
  omega

theorem nearest_even (n : ℤ) (hd : 0 < d) :
    NearestEven ((n:ℚ)/(d:ℚ)) (nearest n d) := by
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have he : |(n:ℚ)/(d:ℚ) - nearest n d| =
      ((|2*(n-nearest n d*d)|:ℤ):ℚ) / (2*(d:ℚ)) := by
    rw [Int.cast_abs,Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_mul,
      abs_mul,abs_of_pos (by decide : (0:ℚ) < 2)]
    rw [div_sub' hd'.ne',mul_comm (d:ℚ),abs_div,abs_of_pos hd']
    field_simp
  obtain ⟨le,tie⟩ := integer_error n hd
  have le' : ((|2*(n-nearest n d*d)|:ℤ):ℚ) ≤ d := by exact_mod_cast le
  unfold NearestEven
  rw [he,div_le_iff₀ (by positivity : (0:ℚ) < 2*d),div_eq_iff (by positivity : (2:ℚ)*d ≠ 0)]
  refine ⟨by linarith,fun h => tie ?_⟩
  have eq : ((|2*(n-nearest n d*d)|:ℤ):ℚ) = d := by linarith
  exact_mod_cast eq

theorem scaled_value (q : ℚ) (bits : ℕ) :
    (scaled q bits:ℚ) / (q.den:ℚ) = q * 2^bits := by
  rw [scaled,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_div_right_comm,Rat.num_div_den]

theorem rounded_even (q : ℚ) (bits : ℕ) : NearestEven (q*2^bits) (roundedInt q bits) := by
  have h := nearest_even (scaled q bits) (den_pos q)
  rwa [Int.cast_natCast,scaled_value] at h

end Fraction
end AtgCheck.Zig.Scalar
