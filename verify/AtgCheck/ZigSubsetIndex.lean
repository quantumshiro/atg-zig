import AtgCheck.ZigRankLoop

/-! The source reports a bad length or first index before attempting
the first binomial. Overlarge coefficients take precedence over
defects in the remainder of the combination. -/
namespace AtgCheck.Zig
open Kernels
open Combinations

namespace SubsetIndex
variable {p n : ℕ}

theorem execute (hp : 0 < p) (hw : p ≤ 64) (hn : Fits p n)
    (fuel : ℕ) (f : Imports) (xs : List ℕ) :
    subsetIndex.run p fuel (Choose.link p fuel f) (n,xs,()) =
      ((n,xs,()),rankResult p n xs) := by
  by_cases h : xs.length ≤ n
  · simp [subsetIndex,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,
      not_lt.mpr h,check_zero,Run.enter,Run.pop]
    simpa only [rankCommit,Prod.mk.injEq] using (rank_start hp hw hn fuel f xs h)
  simp [subsetIndex,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,
    rankResult,h,lt_of_not_ge h,Run.bind,finish]

lemma start_good {xs : List ℕ} (g : Good n 0 xs) :
    xs.length ≤ n ∧ initial n xs = true := by
  refine ⟨by simpa using g.length_bound,?_⟩
  cases xs with
  | nil => rfl
  | cons x xs => exact decide_eq_true g.2.1

theorem success (p n : ℕ) (xs : List ℕ) (i : ℕ) :
    rankResult p n xs = .ok i ↔
      Good n 0 xs ∧ Fits p (n.choose xs.length) ∧ i = rank n 0 xs := by
  unfold rankResult rankTail
  by_cases g : Good n 0 xs
  · rw [if_pos (start_good g),if_pos g]
    by_cases c : n.choose xs.length < 2^p <;> simp [c,g,Fits,eq_comm]
  simp [g]
  split <;> (try split) <;> simp

def Correct (fnc : Fn Rank .word) : Prop :=
  ∀ p fuel f (n : ℕ) (xs : List ℕ), 0 < p → p ≤ 64 → Fits p n →
    let out := fnc.run p fuel (Choose.link p fuel f) (n,xs,())
    out = ((n,xs,()),rankResult p n xs) ∧
    ∀ i, out.2 = .ok i ↔
      Good n 0 xs ∧ Fits p (n.choose xs.length) ∧ i = rank n 0 xs

theorem correct : Correct subsetIndex := by
  intro p fuel f n xs hp hw hn
  rw [execute hp hw hn]
  exact ⟨rfl,success p n xs⟩

end SubsetIndex
end AtgCheck.Zig
