import AtgCheck.ZigNextFill

/-! One pivot-search iteration, including checked intermediate
indices and the early return after a successful suffix rewrite. -/
namespace AtgCheck.Zig
open Kernels
namespace Combinations
variable {p n l i j k x y : ℕ} {xs ys : List ℕ}

def nextBody : Cmd .boolean NextIter :=
  .update r0 .sub (.lit 1) <|
  .guard (.cmp .eq (.slot x2 x0) (.bin .add (.bin .sub x1 (.capacity x2)) x0)) .again <|
  .put r2 x0 (.bin .add (.slot x2 x0) (.lit 1)) fillStmt

theorem next_lowered : nextIter.lower = nextBody := rfl

theorem next_step (hp : 0 < p) (hn : Fits p n) (fuel : ℕ) (f : Imports)
    (ls : List ℕ) (x : ℕ) (rs : List ℕ)
    (len : ls.length + (rs.length+1) ≤ n) (bound : x ≤ n-(rs.length+1)) :
    nextBody.exec p fuel f (ls.length+1,n,packed (ls ++ x::rs),()) =
      if x = n-(rs.length+1) then
        ((ls.length,n,packed (ls ++ x::rs),()),.again)
      else ((ls.length,n,packed (ls ++ (x+1)::List.range' (x+2) rs.length),()),.yield true) := by
  have d : n-(ls.length+(rs.length+1))+ls.length = n-(rs.length+1) := by omega
  have l : Fits p (n-(rs.length+1)) := (Nat.sub_le _ _).trans_lt hn
  by_cases e : x = n-(rs.length+1)
  · simp [nextBody,Cmd.exec,Expr.eval,Ref.read,Ref.set,ok_bind,Cmp.eval,Bin.eval,
      check_one hp,load_join,len,d,check_word l,e,Run.bind]
  have h : x+1+rs.length < n := by omega
  have hx : Fits p (x+1) := (show x+1 ≤ n by omega).trans_lt hn
  have t := fill_exec hp hn fuel f ls x rs h (by omega)
  simp [nextBody,Cmd.exec,Expr.eval,Ref.read,Ref.set,ok_bind,Cmp.eval,Bin.eval,
    check_one hp,load_join,len,d,check_word l,e,check_word hx,write_join,t]

end Combinations
end AtgCheck.Zig
