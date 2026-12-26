import AtgCheck.ZigDecodeStep

/-! Translation of the decrementing while loop. The error cases keep
the precise suffix written before the failing operation. -/
namespace AtgCheck.Zig
open Kernels

namespace Decode

abbrev Answer := Buffer ℕ × Result Unit

def scan : List ℕ → Buffer ℕ → ℕ → Buffer ℕ → Answer
  | [], [], x, out => (out,if x=0 then .ok () else .error (.err .invalidIndex))
  | d::ds, o::bs, x, out =>
    if d=0 then (bs.reverse ++ o::out,.error (.err .invalidDimension))
    else scan ds bs (x/d) (some (x%d)::out)
  | _, bs, _, out => (bs.reverse ++ out,.error (.err .invalidShape))

def index (ds : List ℕ) (n : ℕ) (buf : Buffer ℕ) : Answer :=
  if ds.length = buf.length then scan ds.reverse buf.reverse n []
  else (buf,.error (.err .invalidShape))

def pack (ds : List ℕ) (n : ℕ) (ans : Answer) : Store Decode × Result Unit :=
  ((ds,n,ans.1,()),ans.2)

def last : Cmd .void DecodeIter := .guard (.cmp .ne x0 (.lit 0)) (.err .invalidIndex) .done

def commit (p fuel : ℕ) (f : Imports) (v : Run (Store DecodeIter) Unit) :
    Store Decode × Result Unit :=
  let out := Run.bind v (last.exec p fuel f)
  (out.1.2.2,finish (r := .void) out.2)

def iterate (p fuel : ℕ) (f : Imports) :=
  Run.repeatWhile (fun s => cond.eval p f s) (decodeIter.exec p fuel f)
    (Cmd.done.exec (Γ := DecodeIter) p fuel f) fuel

lemma done (p fuel : ℕ) (f : Imports) (ds : List ℕ) (bs : Buffer ℕ) (x n : ℕ) :
    commit p fuel f (iterate p fuel f (x,0,ds,n,bs,())) =
      pack ds n (scan [] [] x bs) := by
  rw [iterate,Run.repeatWhile_false (fun s => cond.eval p f s) _ _ (test p f x 0 n ds bs)]
  by_cases h : x=0 <;>
    simp [commit,Run.bind,last,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,check_zero,
      h,Run.pure,pack,scan,finish]

variable {p : ℕ}

theorem loop (hp : 0 < p) (fuel : ℕ) (f : Imports)
    (ds tail : List ℕ) (bs rest : Buffer ℕ) (x n : ℕ)
    (h : bs.length = ds.length) (enough : ds.length ≤ fuel) :
    commit p fuel f (iterate p fuel f (x,ds.length,ds.reverse++tail,n,bs.reverse++rest,())) =
      pack (ds.reverse++tail) n (scan ds bs x rest) := by
  induction ds generalizing bs tail fuel rest x with
  | nil =>
    have e : bs = [] := List.length_eq_zero_iff.mp h
    subst bs
    exact done p fuel f tail rest x n
  | cons d ds ih =>
    cases bs with
    | nil => simp at h
    | cons o bs =>
      cases fuel with
      | zero => simp at enough
      | succ fuel =>
        have l := Nat.succ.inj h
        simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
        rw [iterate,Run.repeatWhile_true (fun s => cond.eval p f s) _ _ (test p f x (ds.length+1) n _ _),
          ← show ds.reverse.length = ds.length from List.length_reverse,iteration hp _ f _ _ _ _ _ _ _ _ (by simpa using l),scan]
        simp only [List.length_reverse]
        by_cases q : d = 0
        · rw [if_pos q,if_pos q]
          rfl
        rw [if_neg q,if_neg q]
        exact ih fuel (d::tail) bs (some (x%d)::rest) (x/d) l (Nat.le_of_succ_le_succ enough)

end Decode
end AtgCheck.Zig
