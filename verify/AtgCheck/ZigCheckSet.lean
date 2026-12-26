import AtgCheck.ZigSizeStep
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Range

/-! Indexed iteration and a linked call to the source definition of
layout.contains. The invariant identifies the prefix slice tested for
duplicates. It also determines the first exact error, even on inputs
with multiple defects. -/
namespace AtgCheck.Zig
open Kernels

namespace Contains

def Correct (fnc : Fn Contains .boolean) : Prop :=
  ∀ p fuel f (xs : List ℕ) (i : ℕ),
    fnc.run p fuel f (xs,i,()) = ((xs,i,()),.ok (decide (i ∈ xs)))

theorem correct : Correct contains := by
  intro p fuel f xs i
  simp [contains,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,List.contains_eq_mem,finish]

def link (p fuel : ℕ) (f : Imports) : Imports :=
  { f with contains := fun xs i => (contains.run p fuel f (xs,i,())).2 }

theorem call (p fuel : ℕ) (f : Imports) (xs : List ℕ) (i : ℕ) :
    (link p fuel f).contains xs i = .ok (decide (i ∈ xs)) :=
  congrArg Prod.snd (correct p fuel f xs i)

end Contains

namespace CheckSet

def scan (n : ℕ) (seen : List ℕ) : List ℕ → Result Unit
  | [] => .ok ()
  | i::xs => if i < n then
      if i ∈ seen then .error (.err .duplicateIndex)
      else scan n (seen ++ [i]) xs
    else .error (.err .invalidIndex)

abbrev test (n : ℕ) (xs : List ℕ) := scan n [] xs

def Good (n : ℕ) (xs : List ℕ) : Prop := xs.Nodup ∧ ∀ i ∈ xs, i < n

theorem scan_success (n : ℕ) (seen xs : List ℕ) :
    scan n seen xs = .ok () ↔ Good n xs ∧ ∀ i ∈ xs, i ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [Good,scan]
  | cons i xs ih =>
    by_cases hi : i < n
    · by_cases h : i ∈ seen
      · simp [scan,hi,h]
      simp [scan,hi,h,ih,Good,List.nodup_cons]
      constructor
      · rintro ⟨⟨d,b⟩,g⟩
        exact ⟨⟨⟨fun m => (g i m).2 rfl,d⟩,b⟩,fun j m => (g j m).1⟩
      rintro ⟨⟨⟨a,d⟩,b⟩,g⟩
      exact ⟨⟨d,b⟩,fun j m => ⟨g j m,fun e => a (e ▸ m)⟩⟩
    simp [scan,hi,Good]

theorem success (n : ℕ) (xs : List ℕ) : test n xs = .ok () ↔ Good n xs := by
  simp [test,scan_success]

def action (n : ℕ) (seen : List ℕ) (i : ℕ) : Flow Unit :=
  if i < n then
    if i ∈ seen then .halt (.err .duplicateIndex) else .next
  else .halt (.err .invalidIndex)

theorem iteration (p fuel : ℕ) (f : Imports) (i n : ℕ) (seen xs : List ℕ) :
    let s : Store CheckIter := (i,seen.length,n,seen ++ (i::xs),())
    checkIter.exec p fuel (Contains.link p fuel f) s = (s,action n seen i) := by
  by_cases h : i < n
  · by_cases q : i ∈ seen <;>
      simp [checkIter,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,check_zero,action,
        Run.bind,Run.pure,Contains.call,h,Nat.not_le.mpr h,q]
  simp [checkIter,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,check_zero,action,
    Run.bind,h,le_of_not_gt h]

def effect : Result Unit → Flow Unit
  | .ok _ => .next
  | .error e => .halt e

theorem loop (p fuel : ℕ) (f : Imports) (n : ℕ) (seen xs : List ℕ) :
    Run.indexed (checkIter.exec p fuel (Contains.link p fuel f)) xs seen.length
      (n,seen++xs,()) = ((n,seen++xs,()),effect (scan n seen xs)) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons i xs ih =>
    rw [Run.indexed,iteration p fuel f i n seen xs,scan,action]
    by_cases h : i < n
    · by_cases q : i ∈ seen
      · rw [if_pos h,if_pos q,if_pos h,if_pos q]
        rfl
      rw [if_pos h,if_neg q,if_pos h,if_neg q]
      simpa [Run.pop,Run.step] using ih (seen ++ [i])
    rw [if_neg h,if_neg h]
    rfl

theorem execute (p fuel : ℕ) (f : Imports) (n : ℕ) (xs : List ℕ) :
    checkSet.run p fuel (Contains.link p fuel f) (n,xs,()) = ((n,xs,()),test n xs) := by
  have h := loop p fuel f n [] xs
  simp only [List.length_nil,List.nil_append] at h
  simp [checkSet,Fn.run,Cmd.exec,Expr.eval,Ref.read,h,test]
  cases scan n [] xs <;> exact ⟨rfl,rfl⟩

def Correct (fnc : Fn CheckSet .void) : Prop :=
  ∀ p fuel f (n : ℕ) (xs : List ℕ),
    let out := fnc.run p fuel (Contains.link p fuel f) (n,xs,())
    out = ((n,xs,()),test n xs) ∧ (out.2 = .ok () ↔ Good n xs)

theorem correct : Correct checkSet := by
  intro p fuel f n xs
  rw [execute]
  exact ⟨rfl,success n xs⟩

end CheckSet
end AtgCheck.Zig
