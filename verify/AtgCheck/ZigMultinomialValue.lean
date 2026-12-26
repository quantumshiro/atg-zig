import AtgCheck.ZigMultinomialStep
import Mathlib.Data.Nat.Choose.Multinomial

/-! Prefix decomposition of multinomial coefficients. The executable
recurrence processes counts from the left. Its result is the ordinary
factorial quotient, and agrees with List.multinomial. -/
namespace AtgCheck.Zig.Multinomial

def ways (n : ℕ) : List ℕ → ℕ
  | [] => 1
  | k::ks => (n+k).choose k * ways (n+k) ks

lemma positive (n : ℕ) (xs : List ℕ) : 0 < ways n xs := by
  induction xs generalizing n with
  | nil => exact Nat.one_pos
  | cons k ks ih => exact Nat.mul_pos (Nat.choose_pos (by omega : k ≤ n+k)) (ih _)

def divisor (xs : List ℕ) := (xs.map Nat.factorial).prod

lemma cons (k : ℕ) (ks : List ℕ) :
    divisor (k::ks) = k.factorial * divisor ks := by simp [divisor]

lemma divisor_pos (xs : List ℕ) : 0 < divisor xs := by
  induction xs with
  | nil => exact Nat.one_pos
  | cons k ks ih => rw [cons]; exact Nat.mul_pos (Nat.factorial_pos _) ih

theorem factorial (n : ℕ) (xs : List ℕ) :
    ways n xs * n.factorial * divisor xs = (n+xs.sum).factorial := by
  induction xs generalizing n with
  | nil => simp [divisor,ways]
  | cons k ks ih =>
    rw [ways,cons,List.sum_cons,← add_assoc,← ih]
    rw [← Nat.add_choose_mul_factorial_mul_factorial n k]
    ac_rfl

lemma factorial_mathlib (xs : List ℕ) :
    xs.multinomial * divisor xs = xs.sum.factorial := by
  induction xs with
  | nil => simp [List.multinomial,Finsupp.multinomial,divisor]
  | cons k ks ih =>
    rw [List.multinomial_cons,cons,List.sum_cons]
    calc
      _ = (k+ks.sum).choose k * k.factorial * (ks.multinomial * divisor ks) := by ac_rfl
      _ = _ := by
        rw [ih]
        simpa using Nat.choose_mul_factorial_mul_factorial (show k ≤ k+ks.sum by omega)

theorem mathlib (xs : List ℕ) : ways 0 xs = xs.multinomial := by
  apply Nat.eq_of_mul_eq_mul_right (divisor_pos xs)
  rw [factorial_mathlib]
  simpa using factorial 0 xs

theorem quotient (xs : List ℕ) : ways 0 xs = xs.sum.factorial / divisor xs := by
  rw [← factorial_mathlib,Nat.mul_div_cancel _ (divisor_pos _),mathlib]

end AtgCheck.Zig.Multinomial
