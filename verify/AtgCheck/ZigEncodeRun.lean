import AtgCheck.ZigEncodeStep

/-! Exact error order of the encoder. A length mismatch is checked
before the loop. Earlier overflows take precedence over any bad
coordinates further to the right. -/
namespace AtgCheck.Zig
open Kernels

namespace Encode

def scan (p n : ℕ) : List ℕ → List ℕ → Result ℕ
  | [], [] => .ok n
  | d::ds, i::cs => step p n d i >>= fun m => scan p m ds cs
  | _, _ => .error (.err .invalidShape)

def index (p : ℕ) (ds cs : List ℕ) : Result ℕ :=
  if ds.length = cs.length then scan p 0 ds cs else .error (.err .invalidShape)

private def commit (v : Run (ℕ × List ℕ × List ℕ × Unit) ℕ) : Store Encode × Result ℕ :=
  let out := Run.bind v fun s => (s,.yield s.1)
  (out.1.2,finish (r := .word) out.2)

private theorem loop (p fuel : ℕ) (f : Imports) (a b ds cs : List ℕ) (n : ℕ)
    (h : ds.length = cs.length) :
    commit (Run.zip (encodeIter.exec p fuel f) ds cs (n,a,b,())) =
      ((a,b,()),scan p n ds cs) := by
  induction ds generalizing n cs with
  | nil => cases cs with
    | nil => rfl
    | cons => simp at h
  | cons d ds ih =>
    cases cs with
    | nil => simp at h
    | cons i cs =>
      rw [Run.zip,iteration,scan]
      cases step p n d i with
      | ok m => exact ih cs m (Nat.succ.inj h)
      | error => rfl

theorem execute (p fuel : ℕ) (f : Imports) (ds cs : List ℕ) :
    encode.run p fuel f (ds,cs,()) = ((ds,cs,()),index p ds cs) := by
  by_cases h : ds.length = cs.length
  · simp [encode,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,check_zero,Cmp.eval,index,h,Run.enter,Run.pop]
    simpa only [commit,Prod.mk.injEq] using (loop p fuel f ds cs ds cs 0 h)
  simp [encode,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,index,h,Run.bind,finish]

end Encode
end AtgCheck.Zig
