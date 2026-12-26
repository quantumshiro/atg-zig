import AtgCheck.ZigEncodeRun

/-! The reference row-major mixed-radix index. The final coordinate
has unit stride. It is a bijection also for the empty list, whose
product is one. -/
namespace AtgCheck.Zig
open Kernels

inductive Digits : List ℕ → List ℕ → Prop
  | nil : Digits [] []
  | cons {d i ds cs} (lt : i < d) (rest : Digits ds cs) : Digits (d::ds) (i::cs)

def position : List ℕ → List ℕ → ℕ
  | _::ds, i::cs => i * ds.prod + position ds cs
  | _, _ => 0

namespace Digits
variable {ds cs : List ℕ} {d i : ℕ}

theorem lengths (g : Digits ds cs) : ds.length = cs.length := by
  induction g <;> simp_all

theorem bound (g : Digits ds cs) : position ds cs < ds.prod := by
  induction g with
  | nil => exact Nat.zero_lt_one
  | @cons d i ds cs h _ ih =>
    rw [position,List.prod_cons]
    calc
      i * ds.prod + position ds cs < i*ds.prod + ds.prod := Nat.add_lt_add_left ih _
      _ = (i+1)*ds.prod := (Nat.succ_mul _ _).symm
      _ ≤ d*ds.prod := Nat.mul_le_mul_right _ h

theorem positive (g : Digits ds cs) : 0 < ds.prod := Nat.zero_le _ |>.trans_lt g.bound

theorem snoc (g : Digits ds cs) (hi : i < d) : Digits (ds ++ [d]) (cs ++ [i]) := by
  induction g with
  | nil => exact cons hi nil
  | cons l _ ih => exact cons l ih

theorem append_pos (g : Digits ds cs) (d i : ℕ) :
    position (ds ++ [d]) (cs ++ [i]) = position ds cs * d + i := by
  induction g with
  | nil => simp [position]
  | cons l _ ih =>
    simp only [List.cons_append,position,List.prod_append,List.prod_cons,List.prod_nil,mul_one,
      ih,add_mul,mul_assoc,add_assoc]

theorem unique {bs : List ℕ} (g : Digits ds cs) (h : Digits ds bs)
    (e : position ds cs = position ds bs) : cs = bs := by
  induction g generalizing bs with
  | nil => cases h; rfl
  | @cons d i ds cs hi g ih =>
    cases h with
    | @cons _ j _ ys hj t =>
      rw [position,position] at e
      have eq : i = j := by
        rcases lt_trichotomy i j with l|q|l
        · have f := Nat.mul_le_mul_right ds.prod l
          rw [Nat.succ_mul] at f
          have := g.bound
          omega
        · exact q
        have f := Nat.mul_le_mul_right ds.prod l
        rw [Nat.succ_mul] at f
        have := t.bound
        omega
      subst j
      exact congrArg (i :: ·) (ih t (Nat.add_left_cancel e))

end Digits
end AtgCheck.Zig
