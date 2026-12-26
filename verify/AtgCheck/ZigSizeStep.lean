import AtgCheck.ZigKernels
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Positivity

/-! Exact action of the size kernel at one loop iteration. -/
namespace AtgCheck.Zig
open Kernels

lemma check_zero (p : ℕ) (w : Width) : check p w 0 = .ok 0 :=
  if_pos (by unfold Width.limit; positivity)

lemma check_one {p : ℕ} (h : 0 < p) : check p .ptr 1 = .ok 1 :=
  if_pos (one_lt_pow₀ (by decide : 1 < (2:ℕ)) h.ne')

theorem ok_bind {α β : Type} (a : α) (k : α → Result β) :
    (Except.ok a >>= k) = k a := rfl

theorem err_bind {α β : Type} (e : Stop) (k : α → Result β) :
    (Except.error e >>= k) = .error e := rfl

theorem iff_bind {α β : Type} {h : Prop} [Decidable h] (x y : Result α)
    (k : α → Result β) :
    ((if h then x else y) >>= k) = if h then x >>= k else y >>= k := by
  split <;> rfl

theorem Run.expect_ite {α β S : Type} (s : S) {h : Prop} [Decidable h] (x y : Result α)
    (k : α → Run S β) :
    Run.expect s (if h then x else y) k =
      if h then Run.expect s x k else Run.expect s y k := by
  split <;> rfl

namespace Size

theorem iteration (p fuel : ℕ) (f : Imports) (d n : ℕ) (a : List ℕ) :
    sizeIter.exec p fuel f (d,n,a,()) =
      if d = 0 then ((d,n,a,()),.halt (.err .invalidDimension))
      else if n*d < 2^p then ((d,n*d,a,()),.next)
      else ((d,n,a,()),.halt (.err .overflow)) := by
  by_cases q : n*d < 2^p <;>
    simp [q,sizeIter,Cmd.exec,Expr.eval,Ref.read,Ref.set,ok_bind,
    Cmp.eval,Checked.eval,check,Width.limit,Width.bits,Run.bind,Run.pure]


end Size
end AtgCheck.Zig
