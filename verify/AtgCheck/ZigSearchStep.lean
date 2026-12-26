import AtgCheck.ZigCombinations

/-! The combination decoder scans blocks until the residual index
belongs to the current one. Each rightward move decreases the
remaining supply of candidate indices. -/
namespace AtgCheck.Zig
open Kernels
namespace Combinations
variable {p n l i j k x y : ℕ} {xs ys : List ℕ}
variable {a : ℕ} {bs : Buffer ℕ}

def block (n l k : ℕ) := (n-(l+1)).choose k

theorem search_advance (hp : 0 < p) (hn : Fits p n) (hl : l < n)
    (fuel : ℕ) (f : Imports) (a i j : ℕ) (bs : Buffer ℕ) :
    searchInc.exec p fuel f (a,l,i,n,j,bs,()) = Run.pure (a,l+1,i,n,j,bs,()) := by
  have q : Fits p (l+1) := (Nat.succ_le_of_lt hl).trans_lt hn
  simp [searchInc,Cmd.exec,Expr.eval,Ref.read,Ref.set,check_one hp,Bin.eval,check_word q]

theorem search_step (hp : 0 < p) (hw : p ≤ 64) (hn : Fits p n)
    (hl : l < n) (hb : bs.length = a + (k+1)) (hf : Fits p (block n l k))
    (fuel : ℕ) (f : Imports) (i j : ℕ) :
    searchIter.exec p fuel (Choose.link p fuel f) (a,l,i,n,j,bs,()) =
      if i < block n l k then ((a,l,i,n,j,bs,()),.leave)
      else Run.pure (a,l,i - block n l k,n,j,bs,()) := by
  have call := Choose.call hp hw
    (show Fits p (n-(l+1)) from (Nat.sub_le _ _).trans_lt hn) fuel f k
  unfold block at hf
  rw [checkedWord_ok hf] at call
  have u : a ≤ bs.length := by omega
  have v : 1 ≤ bs.length-a := by omega
  have eq : bs.length-a-1 = k := by omega
  have u' : 1 ≤ n-l := by omega
  have v' : n-l-1 = n-(l+1) := by omega
  unfold block
  by_cases e : i < (n-(l+1)).choose k
  · simp [searchIter,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,Bin.eval,check_one hp,
      hl.le,u,v,eq,u',v',call,e,Run.bind,Run.enter,Run.pop]
  simp [searchIter,Cmd.exec,Expr.eval,Ref.read,Ref.set,ok_bind,Cmp.eval,Bin.eval,check_one hp,
    hl.le,u,v,eq,u',v',call,e,le_of_not_gt e,Run.enter,Run.pop,Run.pure]

end Combinations
end AtgCheck.Zig
