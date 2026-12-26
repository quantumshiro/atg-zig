import AtgCheck.ZigCheckSet
import AtgCheck.ZigTable

/-! The allocating mask kernel and the allocation-free validator
report the same first bad index. On success every slot is initialized
and contains the exact membership bit. -/
namespace AtgCheck.Zig
open Kernels

namespace Mask

def members (xs : List ℕ) (i : ℕ) : Bool := decide (i ∈ xs)
abbrev bits (n : ℕ) (xs : List ℕ) := table n (members xs)

lemma insert (xs : List ℕ) (i : ℕ) :
    Function.update (members xs) i true = members (xs ++ [i]) := by
  funext j
  by_cases e : j = i
  · simp [e,members]
  simp [members,e]

theorem iteration (p fuel : ℕ) (f : Imports) (a : Bool) (n i : ℕ) (seen xs : List ℕ) :
    let s : Store MaskIter := (i,bits n seen,a,n,xs,())
    maskIter.exec p fuel f s =
      if i < n then
        if i ∈ seen then (s,.halt (.err .duplicateIndex))
        else Run.pure (i,bits n (seen ++ [i]),a,n,xs,())
      else (s,.halt (.err .invalidIndex)) := by
  by_cases h : i < n
  · have read : load (bits n seen) i = .ok (decide (i ∈ seen)) := table.read h (members seen)
    have put : write (bits n seen) i true = .ok (bits n (seen ++ [i])) := by
      rw [bits,table.put h,insert]
    by_cases q : i ∈ seen
    · simp [maskIter,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,Run.bind,read,h,
        Nat.not_le.mpr h,q]
    simp [maskIter,Cmd.exec,Expr.eval,Ref.read,Ref.set,ok_bind,Cmp.eval,read,put,h,
      Nat.not_le.mpr h,q]
  simp [maskIter,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,Run.bind,h,le_of_not_gt h]

def build (n : ℕ) (seen xs : List ℕ) : Result (Buffer Bool) := do
  CheckSet.scan n seen xs
  return bits n (seen++xs)

private def commit (v : Run (Buffer Bool × Store Mask) (Buffer Bool)) :
    Store Mask × Result (Buffer Bool) :=
  let out := Run.bind v fun s => (s,.yield s.1)
  (out.1.2,finish (r := .flags) out.2)

private theorem loop (p fuel : ℕ) (f : Imports) (a : Bool) (n : ℕ) (ys seen xs : List ℕ) :
    commit (Run.each (maskIter.exec p fuel f) xs (bits n seen,a,n,ys,())) =
      ((a,n,ys,()),build n seen xs) := by
  induction xs generalizing seen with
  | nil => simp [build,CheckSet.scan]; rfl
  | cons i xs ih =>
    rw [Run.each,Run.enter,iteration,build,CheckSet.scan]
    by_cases h : i < n
    · by_cases q : i ∈ seen
      · rw [if_pos h,if_pos q,if_pos h,if_pos q]
        rfl
      rw [if_pos h,if_neg q,if_pos h,if_neg q]
      have eq := ih (seen++[i])
      rw [build,List.append_assoc,List.singleton_append] at eq
      exact eq
    rw [if_neg h,if_neg h]
    rfl

def result (a : Bool) (n : ℕ) (xs : List ℕ) : Result (Buffer Bool) :=
  if a then build n [] xs else .error (.err .outOfMemory)

theorem execute (p fuel : ℕ) (f : Imports) (a : Bool) (n : ℕ) (xs : List ℕ) :
    mask.run p fuel f (a,n,xs,()) = ((a,n,xs,()),result a n xs) := by
  cases a with
  | false => rfl
  | true =>
    have zero : bits n [] = List.replicate n (some false) := by
      simp [bits,members,table,List.map_const']
    have eq := loop p fuel f true n xs [] xs
    rw [zero] at eq
    exact eq

theorem success (a : Bool) (n : ℕ) (xs : List ℕ) (ys : Buffer Bool) :
    result a n xs = .ok ys ↔ a = true ∧ CheckSet.Good n xs ∧ ys = bits n xs := by
  rw [← CheckSet.success]
  cases a with
  | false => simp [result]
  | true =>
    rw [result,if_pos rfl,build,← CheckSet.test,List.nil_append]
    cases CheckSet.test n xs <;> simp [eq_comm]

def Correct (fnc : Fn Mask .flags) : Prop :=
  ∀ p fuel f (a : Bool) (n : ℕ) (xs : List ℕ),
    let out := fnc.run p fuel f (a,n,xs,())
    out = ((a,n,xs,()),result a n xs) ∧
    ∀ ys, out.2 = .ok ys ↔ a = true ∧ CheckSet.Good n xs ∧ ys = bits n xs

theorem correct : Correct mask := by
  intro p fuel f a n xs
  rw [execute]
  exact ⟨rfl,success a n xs⟩

end Mask
end AtgCheck.Zig
