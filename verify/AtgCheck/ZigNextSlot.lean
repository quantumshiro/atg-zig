import AtgCheck.ZigCombinationNext

/-! Access at a split point of an initialized buffer. For the suffix
fill the subtraction is performed before addition. In particular the
intermediate expression stays in range near maxInt(usize). -/
namespace AtgCheck.Zig
open Kernels
namespace Combinations
variable {p n l i j k x y : ℕ} {xs ys : List ℕ}

def packed (xs : List ℕ) : Buffer ℕ := xs.map some

@[simp] lemma packed_length (xs : List ℕ) : (packed xs).length = xs.length := by simp [packed]

theorem load_join (ls : List ℕ) (x : ℕ) (rs : List ℕ) :
    load (packed (ls ++ x::rs)) ls.length = .ok x := by
  simp [load,get,packed,ok_bind]

theorem write_join (ls : List ℕ) (x : ℕ) (rs : List ℕ) (y : ℕ) :
    write (packed (ls ++ x::rs)) ls.length y = .ok (packed (ls ++ y::rs)) := by
  rw [write,if_pos (by simp)]
  simp only [packed,List.map_append,List.map_cons]
  rw [List.set_append_right _ _ (by simp)]
  simp

abbrev fillBody : Cmd .boolean (("j",.word)::NextIter) := fillNext.lower r3 r0

theorem fill_step (hn : Fits p n) (fuel : ℕ) (f : Imports)
    (ls : List ℕ) (x : ℕ) (acc : List ℕ) (y : ℕ) (rs : List ℕ)
    (h : x+2+acc.length < n) :
    let j := ls.length+1+acc.length
    fillBody.exec p fuel f (j,ls.length,n,packed (ls ++ (x+1)::(acc ++ y::rs)),()) =
      Run.pure (j,ls.length,n,packed (ls ++ (x+1)::(acc ++ (x+2+acc.length)::rs)),()) := by
  have u : ls.length ≤ ls.length+1+acc.length := by omega
  have d : x+1+(ls.length+1+acc.length-ls.length) = x+2+acc.length := by omega
  have fit : Fits p (x+2+acc.length) := h.trans hn
  have w := write_join (ls ++ (x+1)::acc) y rs (x+2+acc.length)
  simp only [List.append_assoc,List.cons_append,List.length_append,List.length_cons] at w
  rw [show ls.length + (acc.length+1) = ls.length+1+acc.length by omega] at w
  simp [fillBody,fillNext,Pointer.Cursor.lower,Cmd.exec,Expr.eval,Ref.read,Ref.set,ok_bind,
    Bin.eval,load_join,u,d,check_word fit,w]

end Combinations
end AtgCheck.Zig
