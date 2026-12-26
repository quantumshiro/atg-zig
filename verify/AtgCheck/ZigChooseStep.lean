import AtgCheck.ZigSizeStep
import Mathlib.Data.Nat.Choose.Basic

/-! Checked binomial recurrence. The u128 multiplication is proved
safe for every target of word width at most 64. Each divExact has a
positive divisor and zero remainder. -/
namespace AtgCheck.Zig
open Kernels

lemma pure_ok {α : Type} (a : α) : (pure a : Result α) = .ok a := rfl

lemma check_word {p x : ℕ} (h : Fits p x) : check p .ptr x = .ok x := if_pos h

lemma check_wide {p x : ℕ} (hp : p ≤ 64) (h : Fits p x) :
    check p .w128 x = .ok x := by
  exact if_pos (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show p ≤ 128 by omega)))

lemma check_product {p x y : ℕ} (hp : p ≤ 64) (hx : Fits p x) (hy : Fits p y) :
    check p .w128 (x*y) = .ok (x*y) := by
  have m := Nat.mul_lt_mul_of_lt_of_lt hx hy
  rw [← pow_add] at m
  exact if_pos (m.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show p+p ≤ 128 by omega)))

def checkedWord (p x : ℕ) : Result ℕ := check p .ptr x (.err .overflow)

lemma checkedWord_ok {p x : ℕ} (h : Fits p x) : checkedWord p x = .ok x := if_pos h

lemma checkedWord_error {p x : ℕ} (h : ¬ Fits p x) :
    checkedWord p x = .error (.err .overflow) := if_neg h

lemma checkedWord_success (p x y : ℕ) :
    checkedWord p x = .ok y ↔ Fits p x ∧ y = x := by
  by_cases h : Fits p x
  · rw [checkedWord_ok h]; simp [h,eq_comm]
  rw [checkedWord_error h]; simp [h]

namespace Choose
variable {p n i : ℕ}

def action (i t n k : ℕ) : Result ℕ → Run (Store ChooseIter) ℕ
  | .ok x => Run.pure (i,x,t,n,k,())
  | .error e => ((i,n.choose i,t,n,k,()),.halt e)

theorem iteration (hp : 0 < p) (hw : p ≤ 64) (hn : Fits p n)
    (hi : i < n) (hc : Fits p (n.choose i)) (fuel : ℕ) (f : Imports) (t k : ℕ) :
    chooseIter.exec p fuel f (i,n.choose i,t,n,k,()) =
      action i t n k (checkedWord p (n.choose (i+1))) := by
  have hsub : Fits p (n-i) := (Nat.sub_le _ _).trans_lt hn
  have hadd : Fits p (i+1) := Nat.succ_le_of_lt hi |>.trans_lt hn
  have rem : n.choose i * (n-i) % (i+1) = 0 := by
    rw [← Nat.choose_succ_right_eq,Nat.mul_mod_left]
  have div : n.choose i * (n-i) / (i+1) = n.choose (i+1) := by
    rw [← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos _)]
  simp [chooseIter,Cmd.exec,Expr.eval,Ref.read,Ref.set,ok_bind,Bin.eval,
    check_one hp,hi.le,check_word hadd,check_wide hw hc,check_wide hw hsub,
    check_wide hw hadd,check_product hw hc hsub,rem,div,pure_ok,checkedWord,Run.enter,Run.pop]
  cases check p .ptr (n.choose (i+1)) (.err .overflow) <;> rfl

end Choose
end AtgCheck.Zig
