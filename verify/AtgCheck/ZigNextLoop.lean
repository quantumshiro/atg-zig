import AtgCheck.ZigNextStep

/-! The suffix already scanned by nextSubset consists precisely
of the largest k available positions. A failed search preserves the
last subset. Otherwise the pivot proof supplies the next rank. -/
namespace AtgCheck.Zig
open Kernels
open Combinations

namespace NextSubset

def Report (n : ℕ) (xs : List ℕ) (out : Store Next × Result Bool) : Prop :=
  (rank n 0 xs + 1 = n.choose xs.length ∧ out = ((n,packed xs,()),.ok false)) ∨
    ∃ ys, Good n 0 ys ∧ ys.length = xs.length ∧ rank n 0 ys = rank n 0 xs + 1 ∧
      out = ((n,packed ys,()),.ok true)

def commit (v : Run (Store NextIter) Bool) : Store Next × Result Bool :=
  let out := Run.bind v fun s => (s,.yield false)
  (out.1.2,finish (r := .boolean) out.2)

def condition (s : Store NextIter) : Result Bool := .ok (decide (0 < s.1))

theorem loop {p n : ℕ} (hp : 0 < p) (hn : Fits p n) (cap : ℕ) (f : Imports)
    (ls : List ℕ) (k fuel : ℕ) (g : Good n 0 (ls ++ last n k))
    (budget : ls.length ≤ fuel) :
    Report n (ls ++ last n k)
      (commit (Run.repeatWhile condition (nextBody.exec p cap f) Run.pure fuel
        (ls.length,n,packed (ls ++ last n k),()))) := by
  induction ls using List.reverseRecOn generalizing k fuel with
  | nil =>
    rw [List.nil_append] at g ⊢
    have hk := g.length_bound
    rw [last_length] at hk
    rw [List.length_nil,Run.repeatWhile_false condition _ _ (s := (0,n,packed (last n k),())) rfl]
    exact .inl ⟨by rw [last_length]; exact (last_rank (n := n) (l := 0) (k := k) (by omega)).2,rfl⟩
  | append_singleton ls x ih =>
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton]
      at g budget ⊢
    cases fuel with
    | zero => omega
    | succ fuel =>
      have len := g.length_bound
      simp only [List.length_append,List.length_cons,last_length,Nat.sub_zero] at len
      have bx := pivot_bound ls g
      have one : condition (ls.length+1,n,packed (ls ++ x::last n k),()) = .ok true := by
        simp [condition]
      rw [Run.repeatWhile_true condition _ _ one,
        next_step hp hn cap f ls x _ (by simpa using len) (by simpa using bx),
        last_length]
      by_cases eq : x = n-(k+1)
      · rw [if_pos eq]
        have t : x::last n k = last n (k+1) := by rw [last_cons (by omega),eq]
        rw [t] at g ⊢
        exact ih (k+1) fuel g (by omega)
      rw [if_neg eq]
      obtain ⟨gy,w,t⟩ := pivot ls g (lt_of_le_of_ne bx eq)
      exact .inr ⟨_,gy,w,t,rfl⟩

end NextSubset
end AtgCheck.Zig
