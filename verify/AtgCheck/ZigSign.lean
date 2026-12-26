import AtgCheck.ZigSizeStep
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! The two u1 accumulators in exterior.splitSign implement the
inversion parity between degree vectors. This proof works directly
on arbitrary lists of naturals, with no bound on the crossing sum. -/
namespace AtgCheck.Zig
open Kernels

namespace Sign

def crosses : List ℕ → List ℕ → ℕ
  | _::ds, e::es => e*ds.sum + crosses ds es
  | _, _ => 0

def sign (ds es : List ℕ) : ℤ := if crosses ds es % 2 = 0 then 1 else -1

def result (ds es : List ℕ) : Result ℤ :=
  if ds.length = es.length then .ok (sign ds es) else .error (.err .invalidShape)

private theorem xor {a : ℕ} (h : a < 2) (b : ℕ) :
    (a ^^^ (b%2)) = (a+b)%2 := by
  rw [← Nat.add_mod_mod a b 2]
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
    rcases Nat.mod_two_eq_zero_or_one b with e | e <;> rw [e] <;> decide

private theorem mul {a : ℕ} (h : a < 2) (b : ℕ) :
    (a &&& (b%2)) = (a*b)%2 := by
  rw [← Nat.mul_mod_mod a b 2]
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
    rcases Nat.mod_two_eq_zero_or_one b with e | e <;> rw [e] <;> decide

theorem iteration (p fuel : ℕ) (f : Imports) (k l u v : ℕ) (a b : List ℕ)
    (hu : u < 2) (hv : v < 2) :
    signIter.exec p fuel f (k,l,u,v,a,b,()) =
      Run.pure (k,l,(u+l)%2,(v+u*k)%2,a,b,()) := by
  simp [signIter,Cmd.exec,Expr.eval,Ref.read,Ref.set,ok_bind,Bin.eval,Width.limit,
    Width.bits,mul hu,xor hu,xor hv]

theorem loop (p fuel : ℕ) (f : Imports) (a b ds es : List ℕ) (u v : ℕ)
    (hu : u < 2) (hv : v < 2) (shape : ds.length = es.length) :
    Run.zip (signIter.exec p fuel f) ds es (u,v,a,b,()) =
      Run.pure ((u+es.sum)%2,(v+u*ds.sum+crosses ds es)%2,a,b,()) := by
  induction ds generalizing u v es with
  | nil =>
    cases es with
    | nil => simp [Run.zip,crosses,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv]
    | cons => simp at shape
  | cons d ds ih =>
    cases es with
    | nil => simp at shape
    | cons e es =>
      rw [Run.zip,iteration _ _ _ _ _ _ _ _ _ hu hv]
      change Run.zip (signIter.exec p fuel f) ds es
        ((u+e)%2,(v+u*d)%2,a,b,()) = _
      rw [ih _ _ _ (by omega) (by omega) (Nat.succ.inj shape),crosses,List.sum_cons,
        List.sum_cons,Nat.mod_add_mod,add_assoc]
      congr 3
      have h : (v+u*d)%2 + (u+e)%2 * ds.sum + crosses ds es ≡
          v+u*d + (u+e)*ds.sum + crosses ds es [MOD 2] :=
        ((Nat.mod_modEq _ 2).add ((Nat.mod_modEq _ 2).mul_right _)).add (Nat.ModEq.refl _)
      exact h.trans (show _ ≡ v+u*(d+ds.sum)+(e*ds.sum+crosses ds es) [MOD 2] from by
        ring_nf; exact Nat.ModEq.refl _)

theorem execute (p fuel : ℕ) (f : Imports) (ds es : List ℕ) :
    splitSign.run p fuel f (ds,es,()) = ((ds,es,()),result ds es) := by
  by_cases h : ds.length = es.length
  · have h1 : signed p .w8 1 = .ok 1 := rfl
    have h2 : signed p .w8 (-1) = .ok (-1) := rfl
    by_cases q : crosses ds es % 2 = 0 <;>
      simp [q,splitSign,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,check_zero,Cmp.eval,result,
      h,Run.enter,Run.pop,loop p fuel f ds es ds es 0 0 (by decide) (by decide) h,
      h1,h2,sign,finish]
  simp [splitSign,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,result,h,Run.bind,finish]

def Correct (fnc : Fn Sign (.i .w8)) : Prop :=
  ∀ p fuel f (ds es : List ℕ), fnc.run p fuel f (ds,es,()) = ((ds,es,()),result ds es)

theorem correct : Correct splitSign := execute

end Sign
end AtgCheck.Zig
