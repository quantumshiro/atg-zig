import AtgCheck.ZigGroupStep

/-! Whole-program result for groupedShape. A length mismatch takes
precedence over allocation failure. The local array is transferred
on success and discarded on failure. -/
namespace AtgCheck.Zig
open Kernels

namespace Group

def scan (p n : ℕ) (v : ℕ → ℕ) : List ℕ → List ℕ → Result (Buffer ℕ)
  | [], [] => .ok (table n v)
  | d::ds, g::gs => step p n v d g >>= fun w => scan p n w ds gs
  | _, _ => .error (.err .invalidShape)

def result (p : ℕ) (a : Bool) (ds gs : List ℕ) (n : ℕ) : Result (Buffer ℕ) :=
  if ds.length = gs.length then
    if a then scan p n (fun _ => 1) ds gs else .error (.err .outOfMemory)
  else .error (.err .invalidShape)

private def commit (v : Run (Buffer ℕ × Store Group) (Buffer ℕ)) :
    Store Group × Result (Buffer ℕ) :=
  let out := Run.bind v fun s => (s,.yield s.1)
  (out.1.2,finish (r := .buffer) out.2)

private theorem loop (p fuel : ℕ) (f : Imports) (a : Bool) (xs ys : List ℕ) (n : ℕ)
    (v : ℕ → ℕ) (ds gs : List ℕ) (h : ds.length = gs.length) :
    commit (Run.zip (groupIter.exec p fuel f) ds gs (table n v,a,xs,ys,n,())) =
      ((a,xs,ys,n,()),scan p n v ds gs) := by
  induction ds generalizing v gs with
  | nil => cases gs with
    | nil => rfl
    | cons => simp at h
  | cons d ds ih =>
    cases gs with
    | nil => simp at h
    | cons g gs =>
      rw [Run.zip,iteration,scan]
      cases step p n v d g with
      | ok w => exact ih w gs (Nat.succ.inj h)
      | error => rfl

theorem execute {p : ℕ} (hp : 0 < p) (fuel : ℕ) (f : Imports) (a : Bool)
    (ds gs : List ℕ) (n : ℕ) :
    groupedShape.run p fuel f (a,ds,gs,n,()) = ((a,ds,gs,n,()),result p a ds gs n) := by
  by_cases h : ds.length = gs.length
  · cases a with
    | true =>
      simp [groupedShape,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,check_one hp,Cmp.eval,
        result,h,Run.enter,Run.pop]
      simpa only [commit,Prod.mk.injEq,table.constant] using
        (loop p fuel f true ds gs n (fun _ => 1) ds gs h)
    | false =>
      simp [groupedShape,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,result,h,finish]
  simp [groupedShape,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,result,h,Run.bind,finish]

end Group
end AtgCheck.Zig
