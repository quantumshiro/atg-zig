import AtgCheck.ZigChoose

/-! Composed execution of multinomial and binomial. The second
cast failure is possible only if the updated product also fails.
The prefix length may overflow even when the product fits. -/
namespace AtgCheck.Zig
open Kernels

namespace Multinomial

def step (p r n k : ℕ) (xs : List ℕ) : Run (Store MultiIter) ℕ :=
  if n+k < 2^p then
    if r*(n+k).choose k < 2^p then
      Run.pure (k,r*(n+k).choose k,n+k,xs,())
    else ((k,r,n+k,xs,()),.halt (.err .overflow))
  else ((k,r,n,xs,()),.halt (.err .overflow))

theorem iteration {p r : ℕ} (hp : 0 < p) (hw : p ≤ 64) (hr : 0 < r) (fuel : ℕ)
    (f : Imports) (n k : ℕ) (xs : List ℕ) :
    multiIter.exec p fuel (Choose.link p fuel f) (k,r,n,xs,()) =
      step p r n k xs := by
  by_cases h : n+k < 2^p
  · have call := Choose.call hp hw (show Fits p (n+k) from h) fuel f k
    by_cases q : Fits p ((n+k).choose k)
    · rw [checkedWord_ok q] at call
      by_cases u : r * (n+k).choose k < 2^p <;>
        simp [multiIter,Cmd.exec,Expr.eval,Ref.read,Ref.set,ok_bind,Checked.eval,check,
          Width.limit,Width.bits,step,h,call,u]
    rw [checkedWord_error q] at call
    have u : ¬ r * (n+k).choose k < 2^p :=
      fun e => q ((Nat.le_mul_of_pos_left _ hr).trans_lt e)
    simp [multiIter,Cmd.exec,Expr.eval,Ref.read,Ref.set,ok_bind,err_bind,Checked.eval,check,
      Width.limit,Width.bits,step,h,call,u]
  simp [multiIter,Cmd.exec,Expr.eval,Ref.read,ok_bind,Checked.eval,check,Width.limit,Width.bits,
    step,h]

end Multinomial
end AtgCheck.Zig
