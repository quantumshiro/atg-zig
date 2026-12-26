import AtgCheck.ZigSizeStep

/-! Translation from the executable command to the first-error
product recurrence. The returned argument environment is unchanged. -/
namespace AtgCheck.Zig
open Kernels

namespace Size

def product (p : ℕ) (n : ℕ) : List ℕ → Result ℕ
  | [] => .ok n
  | d::ds =>
    if d = 0 then .error (.err .invalidDimension)
    else if n*d < 2^p then product p (n*d) ds
    else .error (.err .overflow)

private def commit (v : Run (ℕ × List ℕ × Unit) ℕ) : Store Size × Result ℕ :=
  let out := Run.bind v fun s => (s,.yield s.1)
  (out.1.2,finish (r := .word) out.2)

private theorem loop (p fuel : ℕ) (f : Imports) (a ds : List ℕ) (n : ℕ) :
    commit (Run.each (sizeIter.exec p fuel f) ds (n,a,())) =
      ((a,()),product p n ds) := by
  induction ds generalizing n with
  | nil => rfl
  | cons d ds ih =>
    rw [Run.each,Run.enter,iteration,product]
    by_cases h : d = 0
    · rw [if_pos h,if_pos h]
      rfl
    rw [if_neg h,if_neg h]
    by_cases g : n*d < 2^p
    · rw [if_pos g,if_pos g]
      exact ih (n*d)
    rw [if_neg g,if_neg g]
    rfl

variable {p : ℕ}

theorem execute (hp : 0 < p) (fuel : ℕ) (f : Imports) (a : List ℕ) :
    size.run p fuel f (a,()) = ((a,()),product p 1 a) := by
  simp only [size,Fn.run,Cmd.exec,Expr.eval,Ref.read,check_one hp,Run.expect_ok]
  exact loop p fuel f a a 1

end Size
end AtgCheck.Zig
