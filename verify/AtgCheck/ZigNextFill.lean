import AtgCheck.ZigNextSlot

/-! An induction over the outstanding suffix. Each pointer store
writes the next consecutive element while leaving the pivot and all
earlier slots intact. -/
namespace AtgCheck.Zig
open Kernels
namespace Combinations
variable {p n l i j k x y : ℕ} {xs ys : List ℕ}

theorem fill_loop (hn : Fits p n) (fuel : ℕ) (f : Imports)
    (ls : List ℕ) (x : ℕ) (acc rs : List ℕ) (h : x+1+acc.length+rs.length < n) :
    Run.each (fillBody.exec p fuel f) (List.range' (ls.length+1+acc.length) rs.length)
      (ls.length,n,packed (ls ++ (x+1)::(acc++rs)),()) =
        Run.pure (ls.length,n,packed
          (ls ++ (x+1)::(acc ++ List.range' (x+2+acc.length) rs.length)),()) := by
  induction rs generalizing acc with
  | nil => rfl
  | cons y rs ih =>
    simp only [List.length_cons] at h ⊢
    rw [List.range'_succ,Run.each,Run.enter,fill_step hn fuel f ls x acc y rs (by omega)]
    have e := ih (acc ++ [x+2+acc.length]) (by simp; omega)
    simp only [List.length_append,List.length_singleton,List.append_assoc,
      List.singleton_append,← add_assoc] at e
    rw [List.range'_succ]
    exact e

theorem fill (hn : Fits p n) (fuel : ℕ) (f : Imports) (ls : List ℕ) (x : ℕ)
    (rs : List ℕ) (h : x+1+rs.length < n) :
    Run.each (fillBody.exec p fuel f) (List.range' (ls.length+1) rs.length)
      (ls.length,n,packed (ls ++ (x+1)::rs),()) =
        Run.pure (ls.length,n,packed (ls ++ (x+1)::List.range' (x+2) rs.length),()) :=
  fill_loop hn fuel f ls x [] rs h

def fillStmt : Cmd .boolean NextIter :=
  .range (.bin .add x0 (.lit 1)) (.capacity x2) "j" fillBody (.ret (.boolean true))

theorem fill_exec (hp : 0 < p) (hn : Fits p n) (fuel : ℕ) (f : Imports)
    (ls : List ℕ) (x : ℕ) (rs : List ℕ) (h : x+1+rs.length < n) (m : ls.length < n) :
    fillStmt.exec p fuel f (ls.length,n,packed (ls ++ (x+1)::rs),()) =
      ((ls.length,n,packed (ls ++ (x+1)::List.range' (x+2) rs.length),()),.yield true) := by
  have e : Fits p (ls.length+1) := (Nat.succ_le_of_lt m).trans_lt hn
  have u : ls.length+1 ≤ ls.length+(rs.length+1) := by omega
  have v : ls.length+(rs.length+1)-(ls.length+1) = rs.length := by omega
  simp [fillStmt,Cmd.exec,Expr.eval,Ref.read,Bin.eval,ok_bind,check_one hp,check_word e,
    u,v,fill hn fuel f ls x rs h]

end Combinations
end AtgCheck.Zig
