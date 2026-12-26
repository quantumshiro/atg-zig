import AtgCheck.ZigSize

/-! A mixed-radix step checks its coordinate before either arithmetic
operation. The two overflow paths can be joined because the running
index and coordinates are unsigned. -/
namespace AtgCheck.Zig
open Kernels

namespace Encode

def step (p n d i : ℕ) : Result ℕ :=
  if i < d then
    if n*d+i < 2^p then .ok (n*d+i) else .error (.err .overflow)
  else .error (.err .invalidIndex)

private def state (d i n : ℕ) (a b : List ℕ) : Store EncodeIter := (d,i,n,a,b,())

theorem iteration (p fuel : ℕ) (f : Imports) (d i n : ℕ) (a b : List ℕ) :
    encodeIter.exec p fuel f (d,i,n,a,b,()) =
      Run.expect (d,i,n,a,b,()) (step p n d i) fun v => (state d i v a b,.next) := by
  by_cases l : i < d
  · have g := not_le.mpr l
    by_cases h : n*d < 2^p
    · by_cases t : n*d+i < 2^p <;>
        simp [encodeIter,Cmd.exec,Expr.eval,Ref.read,Ref.set,ok_bind,
          Cmp.eval,Checked.eval,check,Width.limit,Width.bits,Run.pure,
          g,h,t,state,step,l]
    have q := not_lt.mpr ((le_of_not_gt h).trans (Nat.le_add_right _ i))
    simp [encodeIter,Cmd.exec,Expr.eval,Ref.read,ok_bind,err_bind,
      Cmp.eval,Checked.eval,check,Width.limit,Width.bits,g,h,q,step,l]
  have g := le_of_not_gt l
  simp [encodeIter,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,g,step,l]

end Encode
end AtgCheck.Zig
