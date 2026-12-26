import AtgCheck.ZigSizeStep
import Mathlib.Data.Nat.GCD.Basic

/-! Total correctness of the u256 Euclidean algorithm. Two successive
remainders at least halve a positive divisor. The worst-case iteration
budget used here is twice the width, independent of the operands. -/
namespace AtgCheck.Zig
open Kernels

namespace Gcd

def cost (a b : ℕ) : ℕ := if h : b = 0 then 0 else cost b (a%b) + 1
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

lemma halve {b r : ℕ} (h : r < b) (hr : 0 < r) : 2 * (b%r) < b := by
  by_cases e : 2*r ≤ b
  · have := Nat.mod_lt b hr
    omega
  rw [Nat.mod_eq_sub_mod h.le,Nat.mod_eq_of_lt (by omega : b-r < r)]
  omega

theorem bound {a b w : ℕ} (h : Fits w b) : cost a b ≤ 2*w := by
  induction w generalizing a b with
  | zero =>
    simp [Fits] at h
    simp [cost,h]
  | succ w ih =>
    by_cases hb : b = 0
    · simp [cost,hb]
    rw [cost,dif_neg hb]
    by_cases hr : a%b = 0
    · rw [cost,dif_pos hr]
      omega
    rw [cost,dif_neg hr]
    have m := halve (Nat.mod_lt a (Nat.pos_of_ne_zero hb)) (Nat.pos_of_ne_zero hr)
    unfold Fits at h
    rw [pow_succ] at h
    have e := ih (a := a%b) (b := b%(a%b)) (by unfold Fits; omega)
    omega

def cond : Expr GcdIter .boolean := .cmp .ne x0 (.lit 0)

theorem loop (p cap : ℕ) (f : Imports) (x y a b fuel : ℕ) (enough : cost a b ≤ fuel) :
    Run.repeatWhile (fun s => cond.eval p f s) (gcdIter.exec p cap f)
      (fun s => Run.pure s) fuel (b,a,x,y,()) =
        Run.pure (0,Nat.gcd a b,x,y,()) := by
  induction fuel generalizing a b with
  | zero =>
    have hz : b = 0 := by
      by_contra h
      rw [cost,dif_neg h] at enough
      omega
    subst b
    rw [Run.repeatWhile_false,Nat.gcd_zero_right]
    simp [cond,Expr.eval,Ref.read,ok_bind,Cmp.eval,check_zero]
  | succ fuel ih =>
    by_cases hb : b = 0
    · subst b
      rw [Run.repeatWhile_false,Nat.gcd_zero_right]
      simp [cond,Expr.eval,Ref.read,ok_bind,Cmp.eval,check_zero]
    rw [cost,dif_neg hb] at enough
    rw [Run.repeatWhile_true]
    · have h : Nat.gcd a b = Nat.gcd b (a%b) := by
        rw [Nat.gcd_comm a b,Nat.gcd_rec b a,Nat.gcd_comm (a%b) b]
      rw [h]
      simpa [gcdIter,Cmd.exec,Expr.eval,Ref.read,Ref.set,ok_bind,Bin.eval,hb,Run.enter,
        Run.pop,Run.pure,Run.step,Run.bind] using (ih b (a%b) (by omega))
    simp [cond,Expr.eval,Ref.read,ok_bind,Cmp.eval,check_zero,hb]

theorem execute (p fuel : ℕ) (f : Imports) (x y : ℕ) (enough : cost x y ≤ fuel) :
    gcd.run p fuel f (x,y,()) = ((x,y,()),.ok (Nat.gcd x y)) := by
  change (Fn.mk "gcd" false .none (.decl "a" true false x0
    (.decl "b" true false x2 (.loop cond .done gcdIter (.ret x1))))).run
      p fuel f (x,y,()) = _
  simp [Fn.run,Cmd.exec,Expr.eval,Ref.read,Run.enter,Run.pop,loop p fuel f x y x y fuel enough,finish]

def Correct (fnc : Fn Gcd (.u .w256)) : Prop :=
  ∀ p fuel f (x y : ℕ), Fits 256 x → Fits 256 y → 512 ≤ fuel →
    fnc.run p fuel f (x,y,()) = ((x,y,()),.ok (Nat.gcd x y)) ∧ Fits 256 (Nat.gcd x y)

theorem correct : Correct gcd := by
  intro p fuel f x y hx hy enough
  refine ⟨execute _ _ _ x y ((bound hy).trans enough),?_⟩
  by_cases h : x = 0
  · simpa [h] using hy
  exact (Nat.gcd_le_left y (Nat.pos_of_ne_zero h)).trans_lt hx

end Gcd
end AtgCheck.Zig
