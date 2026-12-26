import AtgCheck.ZigTable

/-! One grouped-shape step, including the order of group bounds,
zero dimensions, and checked multiplication on the selected slot. -/
namespace AtgCheck.Zig
open Kernels

namespace Group

def pushed (v : ℕ → ℕ) (g d : ℕ) := Function.update v g (v g * d)

def step (p n : ℕ) (v : ℕ → ℕ) (d g : ℕ) : Result (ℕ → ℕ) :=
  if g < n then
    if d = 0 then .error (.err .invalidDimension)
    else if v g * d < 2^p then .ok (pushed v g d) else .error (.err .overflow)
  else .error (.err .invalidIndex)

def outcome (a : Bool) (ds gs : List ℕ) (n : ℕ) (v : ℕ → ℕ) (d g : ℕ) :
    Result (ℕ → ℕ) → Run (Store GroupIter) (Buffer ℕ)
  | .ok w => Run.pure (d,g,table n w,a,ds,gs,n,())
  | .error e => ((d,g,table n v,a,ds,gs,n,()),.halt e)

theorem iteration (p fuel : ℕ) (f : Imports) (a : Bool) (ds gs : List ℕ) (n : ℕ)
    (v : ℕ → ℕ) (d g : ℕ) :
    groupIter.exec p fuel f (d,g,table n v,a,ds,gs,n,()) =
      outcome a ds gs n v d g (step p n v d g) := by
  by_cases h : g < n
  · by_cases q : d = 0
    · simp [groupIter,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,check_zero,Run.bind,
        step,outcome,h,Nat.not_le.mpr h,q]
    by_cases m : v g * d < 2^p
    · simp [groupIter,Cmd.exec,Expr.eval,Ref.read,Ref.set,ok_bind,Cmp.eval,step,outcome,h,
        Nat.not_le.mpr h,q,table.read h,Checked.eval,check,Width.limit,Width.bits,
        m,table.put h,pushed]
    simp [groupIter,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,step,outcome,h,
      Nat.not_le.mpr h,q,table.read h,Checked.eval,check,Width.limit,Width.bits,m]
  simp [groupIter,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,Run.bind,step,outcome,h,le_of_not_gt h]

end Group
end AtgCheck.Zig
