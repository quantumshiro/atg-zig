import AtgCheck.ZigEncode

/-! The output buffer may be uninitialized. Each successful iteration
writes exactly one new digit, from the end of the slice backwards. -/
namespace AtgCheck.Zig
open Kernels

theorem get_suffix {α : Type} (as : List α) (x : α) (bs : List α) :
    get (as ++ x::bs) as.length = .ok x := by
  rw [get,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem write_suffix {α : Type} (as : Buffer α) (i : ℕ) (h : as.length = i)
    (o : Option α) (bs : Buffer α) (x : α) :
    write (as ++ o::bs) i x = .ok (as ++ some x::bs) := by
  subst i
  rw [write,if_pos (by simp),List.set_append_right _ _ le_rfl,Nat.sub_self,List.set_cons_zero]

namespace Decode

def cond : Expr DecodeIter .boolean := .cmp .gt x1 (.lit 0)

lemma test (p : ℕ) (f : Imports) (x i n : ℕ) (ds : List ℕ) (bs : Buffer ℕ) :
    cond.eval p f (x,i,ds,n,bs,()) = .ok (decide (i>0)) := by
  simp [cond,Expr.eval,Cmp.eval,Ref.read,check_zero,ok_bind]

variable {p : ℕ}

theorem iteration (hp : 0 < p) (fuel : ℕ) (f : Imports)
    (d x n : ℕ) (ds tail : List ℕ) (bs rest : Buffer ℕ) (o : Option ℕ)
    (h : bs.length = ds.length) :
    decodeIter.exec p fuel f (x,ds.length+1,ds++d::tail,n,bs++o::rest,()) =
      if d = 0 then ((x,ds.length,ds++d::tail,n,bs++o::rest,()),.halt (.err .invalidDimension))
      else ((x/d,ds.length,ds++d::tail,n,bs++some (x%d)::rest,()),.next) := by
  by_cases g : d=0
  · simp [decodeIter,Cmd.exec,Ref.read,Ref.set,Expr.eval,ok_bind,check_one hp,check_zero,
      Bin.eval,Cmp.eval,get_suffix,g,Run.bind]
  simp [decodeIter,Cmd.exec,Ref.read,Ref.set,Expr.eval,ok_bind,check_one hp,check_zero,
    Bin.eval,Cmp.eval,get_suffix,g,write_suffix bs _ h,Run.pure]

end Decode
end AtgCheck.Zig
