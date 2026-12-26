import AtgCheck.BinaryRows
import Mathlib.Data.Nat.Bitwise

/-! Binary digits of an integer table. Every level has one common
exponent. An entry may have a different sign from its neighbors. -/
namespace AtgCheck.Planes
open Finset
variable {h j i k n x : ℕ}

def decode (b : ℕ → Bool) (n : ℕ) := ∑ i ∈ range n, 2^i*(b i).toNat

theorem digits (x n : ℕ) : decode x.testBit n + 2^n*(x/2^n) = x := by
  induction n with
  | zero => simp [decode]
  | succ n ih =>
    have d : (x.testBit n).toNat = (x/2^n)%2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases g : (x/2^n)%2=1
      · simp [g]
      · rw [show (x/2^n)%2=0 by omega]
        decide
    rw [decode,sum_range_succ,d,pow_succ,← Nat.div_div_eq_div_mul]
    rw [decode] at ih
    linarith only [ih,congrArg (2^n * ·) (Nat.mod_add_div (x/2^n) 2)]

theorem recover (h : x<2^n) : decode x.testBit n = x := by
  simpa only [Nat.div_eq_of_lt h,mul_zero,add_zero] using digits x n

theorem short (b : ℕ → Bool) (n) : decode b n < 2^n := by
  induction n with
  | zero => simp [decode]
  | succ n ih =>
    rw [decode,sum_range_succ,pow_succ]
    rw [decode] at ih
    cases b n <;> simp <;> omega

theorem digit (b : ℕ → Bool) (p : i<n) : (decode b n).testBit i = b i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [show decode b (n+1)=decode b n+2^n*(b n).toNat by rw [decode,decode,sum_range_succ]]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with rfl | e
    · cases h : b i
      · simpa [h] using Nat.testBit_eq_false_of_lt (short b i)
      · rw [Bool.toNat_true,mul_one,add_comm,Nat.testBit_two_pow_add_eq,
          Nat.testBit_eq_false_of_lt (short b i)]
        rfl
    · cases b n
      · simpa using ih e
      · rw [Bool.toNat_true,mul_one,add_comm,Nat.testBit_two_pow_add_gt e]
        exact ih e

def signed (z : ℤ) (i : ℕ) : ℤ := z.sign * (z.natAbs.testBit i).toNat

theorem ternary (z : ℤ) (i : ℕ) : signed z i ∈ ({-1,0,1} : Finset ℤ) := by
  unfold signed
  cases z.natAbs.testBit i <;> simp
  omega

theorem restore {z : ℤ} (p : z.natAbs < 2^n) :
    ∑ i ∈ range n, (2:ℤ)^i*signed z i = z := by
  have t : ∑ i ∈ range n, (2:ℤ)^i*((z.natAbs.testBit i).toNat:ℤ) = z.natAbs := by
    exact_mod_cast recover p
  calc
    _ = z.sign * (∑ i ∈ range n, (2:ℤ)^i*((z.natAbs.testBit i).toNat:ℤ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by rw [signed]; ring
    _ = z := by rw [t,Int.sign_mul_natAbs]

end AtgCheck.Planes
