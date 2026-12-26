import AtgCheck.ZigCombinations

/-! A call to subsetIndex examines one candidate at a time. Both
binomial calls use the validated source implementation. The number
of combinations remaining controls the partial sum and both casts. -/
namespace AtgCheck.Zig
open Kernels
namespace Combinations
variable {p n l i j k x y : ℕ} {xs ys : List ℕ}
variable {r a : ℕ}

theorem rank_bad (p fuel : ℕ) (f : Imports) (a x r l n : ℕ) (ys : List ℕ)
    (h : ¬ (l ≤ x ∧ x < n)) :
    rankIter.exec p fuel f (x,a,r,l,n,ys,()) =
      ((x,a,r,l,n,ys,()),.halt (.err .invalidIndex)) := by
  rcases (show x < l ∨ n ≤ x by omega) with u | u
  · simp [rankIter,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,u,pure_ok,Run.bind]
  by_cases e : x < l <;> simp [rankIter,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,
    e,u,pure_ok,Run.bind]

theorem rank_large (hp : 0 < p) (hw : p ≤ 64) (hn : Fits p n)
    (fuel : ℕ) (f : Imports) (x r l : ℕ) (ys : List ℕ) (hi : a ≤ ys.length)
    (h : l ≤ x ∧ x < n) (u : ¬ Fits p ((n-l).choose (ys.length-a))) :
    rankIter.exec p fuel (Choose.link p fuel f) (x,a,r,l,n,ys,()) =
      ((x,a,r,l,n,ys,()),.halt (.err .overflow)) := by
  have hl := h.1.trans h.2.le
  have call := Choose.call hp hw (show Fits p (n-l) from (Nat.sub_le _ _).trans_lt hn)
    fuel f (ys.length-a)
  rw [checkedWord_error u] at call
  simp [rankIter,Cmd.exec,Expr.eval,Ref.read,ok_bind,err_bind,Cmp.eval,Bin.eval,
    Nat.not_lt.mpr h.1,Nat.not_le.mpr h.2,hi,hl,call,Run.enter,Run.pop]

theorem rank_step (hp : 0 < p) (hw : p ≤ 64) (hn : Fits p n)
    (fuel : ℕ) (f : Imports) (x r l : ℕ) (ys : List ℕ) (hi : a ≤ ys.length)
    (h : l ≤ x ∧ x < n) (u : Fits p (r+(n-l).choose (ys.length-a))) :
    rankIter.exec p fuel (Choose.link p fuel f) (x,a,r,l,n,ys,()) =
      Run.pure (x,a,r+skip n l (ys.length-a) x,x+1,n,ys,()) := by
  have hl := h.1.trans h.2.le
  have callL := Choose.call hp hw (show Fits p (n-l) from (Nat.sub_le _ _).trans_lt hn)
    fuel f (ys.length-a)
  have callX := Choose.call hp hw (show Fits p (n-x) from (Nat.sub_le _ _).trans_lt hn)
    fuel f (ys.length-a)
  have fitL : Fits p ((n-l).choose (ys.length-a)) := (Nat.le_add_left _ r).trans_lt u
  have e := first_le (n := n) h.1 (ys.length-a)
  have fitX : Fits p ((n-x).choose (ys.length-a)) := e.trans_lt fitL
  rw [checkedWord_ok fitL] at callL
  rw [checkedWord_ok fitX] at callX
  have fit : check p .ptr (r+skip n l (ys.length-a) x) (.err .overflow) =
      .ok (r+skip n l (ys.length-a) x) :=
    if_pos ((Nat.add_le_add_left (Nat.sub_le _ _) r).trans_lt u)
  have hnext : Fits p (x+1) := (Nat.succ_le_of_lt h.2).trans_lt hn
  unfold skip at fit ⊢
  simp [rankIter,Cmd.exec,Expr.eval,Ref.read,Ref.set,ok_bind,Cmp.eval,Bin.eval,Checked.eval,
    Nat.not_lt.mpr h.1,Nat.not_le.mpr h.2,hi,hl,h.2.le,callL,callX,e,fit,check_word hnext,
    check_one hp,Run.enter,Run.pop,Run.pure]

end Combinations
end AtgCheck.Zig
