import AtgCheck.ZigSubsetLoop

/-! Total correctness of combinatorics.subset. A failing initial
count or invalid index leaves the entire caller buffer untouched.
Every success writes the unique increasing subset with that rank. -/
namespace AtgCheck.Zig
open Kernels
open Combinations

namespace Subset

def lowered : Fn Kernels.Subset .void := ⟨"subset",true,.inferred,
  .guard (.cmp .ge x1 (.binomial x0 (.capacity x2))) (.err .invalidIndex) <|
  .decl (t := .word) "j" true false x1 <|
  .decl (t := .word) "x" true true (.lit 0) <|
  .range (.lit 0) (.capacity x4) "k" unrankBody .done⟩

theorem source : subset.run = lowered.run := subset.compiled rfl

def Report (p n i : ℕ) (bs : Buffer ℕ) (out : Store Kernels.Subset × Result Unit) : Prop :=
  if n.choose bs.length < 2^p then
    if i < n.choose bs.length then
      ∃ xs : List ℕ, Good n 0 xs ∧ xs.length = bs.length ∧ rank n 0 xs = i ∧
        out = ((n,i,xs.map some,()),.ok ())
    else out = ((n,i,bs,()),.error (.err .invalidIndex))
  else out = ((n,i,bs,()),.error (.err .overflow))

variable {p n fuel : ℕ}

theorem execute (hp : 0 < p) (hw : p ≤ 64) (hn : Fits p n) (budget : n ≤ fuel)
    (f : Imports) (i : ℕ) (bs : Buffer ℕ) :
    Report p n i bs (subset.run p fuel (Choose.link p fuel f) (n,i,bs,())) := by
  rw [source,Report]
  have call := Choose.call hp hw hn fuel f bs.length
  by_cases h : n.choose bs.length < 2^p
  · rw [if_pos h]
    rw [checkedWord_ok (show Fits p (n.choose bs.length) from h)] at call
    by_cases hi : i < n.choose bs.length
    · rw [if_pos hi]
      obtain ⟨xs,y,j,g,len,idx,ex⟩ := unrank_loop hp hw hn f i budget bs.length 0 0 i bs
        (by simp) h hi
      refine ⟨xs,g,len,idx,?_⟩
      simp [lowered,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,call,
        Nat.not_le.mpr hi,check_zero,Run.enter,Run.pop,ex,finish]
      exact ⟨rfl,rfl⟩
    rw [if_neg hi]
    simp [lowered,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,call,
      le_of_not_gt hi,Run.bind,finish]
  rw [if_neg h]
  rw [checkedWord_error (show ¬ Fits p (n.choose bs.length) from h)] at call
  simp [lowered,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,call,finish]

theorem success {i : ℕ} {bs : Buffer ℕ} {out : Store Kernels.Subset × Result Unit}
    (h : Report p n i bs out) :
    out.2 = .ok () ↔ Fits p (n.choose bs.length) ∧ i < n.choose bs.length := by
  unfold Report at h
  split at h
  · rename_i fit
    split at h
    · rename_i hi
      obtain ⟨_,_,_,_,rfl⟩ := h
      simp [fit,hi,Fits]
    rename_i hi
    simp [h,hi]
  rename_i fit
  simp [h,fit,Fits]

def Correct (fnc : Pointer.Program Kernels.Subset .void) : Prop :=
  ∀ p fuel f (n i : ℕ) (bs : Buffer ℕ), 0 < p → p ≤ 64 → Fits p n → n ≤ fuel →
    let out := fnc.run p fuel (Choose.link p fuel f) (n,i,bs,())
    Report p n i bs out ∧
    (out.2 = .ok () ↔ Fits p (n.choose bs.length) ∧ i < n.choose bs.length)

theorem correct : Correct subset := by
  intro p fuel f n i bs hp hw hn budget
  have h := execute hp hw hn budget f i bs
  exact ⟨h,success h⟩

end Subset
end AtgCheck.Zig
