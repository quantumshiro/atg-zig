import AtgCheck.ZigRankStep

/-! The accumulated rank plus the size of the remaining block
never increases. Once the initial count fits, none of the binomial
calls or additions can overflow, even on invalid later inputs. -/
namespace AtgCheck.Zig
open Kernels
namespace Combinations
variable {p n l i j k x y : ℕ} {xs ys : List ℕ}

def rankCommit (v : Run (ℕ × ℕ × Store Rank) ℕ) : Store Rank × Result ℕ :=
  let out := Run.bind v fun s => (s,.yield s.1)
  (out.1.2.2,finish (r := .word) out.2)

def rankTail (n l r : ℕ) (xs : List ℕ) : Result ℕ :=
  if Good n l xs then .ok (r + rank n l xs) else .error (.err .invalidIndex)

theorem rank_loop (hp : 0 < p) (hw : p ≤ 64) (hn : Fits p n) (fuel : ℕ) (f : Imports)
    (ys xs : List ℕ) (a l r : ℕ) (count : a + xs.length = ys.length)
    (h : Fits p (r+(n-l).choose xs.length)) :
    rankCommit (Run.indexed (rankIter.exec p fuel (Choose.link p fuel f)) xs a
      (r,l,n,ys,())) = ((n,ys,()),rankTail n l r xs) := by
  induction xs generalizing a l r with
  | nil => rw [rankTail,if_pos (show Good n l [] from trivial),rank,add_zero]; rfl
  | cons x xs ih =>
    rw [Run.indexed]
    by_cases e : l ≤ x ∧ x < n
    · have len : ys.length-a = xs.length+1 := by simp only [List.length_cons] at count; omega
      have u : Fits p (r+(n-l).choose (ys.length-a)) := by rw [len]; exact h
      rw [rank_step hp hw hn fuel f x r l ys (by omega) e u,len]
      have q : Fits p (r + skip n l (xs.length+1) x + (n-(x+1)).choose xs.length) := by
        rw [add_assoc]
        exact (Nat.add_le_add_left (room e.1 e.2 _) r).trans_lt h
      have it := ih (a+1) (x+1) (r+skip n l (xs.length+1) x) (by omega) q
      have t : rankTail n l r (x::xs) =
          rankTail n (x+1) (r+skip n l (xs.length+1) x) xs := by
        simp [rankTail,Good,e.1,e.2,rank,add_assoc]
      rw [t]
      exact it
    have ng : ¬ Good n l (x::xs) := fun g => e ⟨g.1,g.2.1⟩
    rw [rank_bad _ _ _ _ _ _ _ _ _ e,rankTail,if_neg ng]
    rfl

def initial (n : ℕ) : List ℕ → Bool
  | [] => true
  | x::_ => decide (x < n)

def rankResult (p n : ℕ) (xs : List ℕ) : Result ℕ :=
  if xs.length ≤ n ∧ initial n xs = true then
    if n.choose xs.length < 2^p then rankTail n 0 0 xs else .error (.err .overflow)
  else .error (.err .invalidIndex)

theorem rank_start (hp : 0 < p) (hw : p ≤ 64) (hn : Fits p n) (fuel : ℕ) (f : Imports)
    (xs : List ℕ) (count : xs.length ≤ n) :
    rankCommit (Run.indexed (rankIter.exec p fuel (Choose.link p fuel f)) xs 0
      (0,0,n,xs,())) = ((n,xs,()),rankResult p n xs) := by
  by_cases s : initial n xs = true
  · rw [rankResult,if_pos ⟨count,s⟩]
    by_cases good : n.choose xs.length < 2^p
    · rw [if_pos good]
      exact rank_loop hp hw hn fuel f xs xs 0 0 0 (by simp) (by simpa [Fits] using good)
    rw [if_neg good]
    cases xs with
    | nil =>
      simp [one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp.ne'] at good
    | cons x xs =>
      have h : x < n := by simpa [initial] using s
      rw [Run.indexed,rank_large hp hw hn fuel f x 0 0 _ (Nat.zero_le _) ⟨Nat.zero_le _,h⟩
        (by simpa [Fits] using good)]
      rfl
  rw [rankResult,if_neg (fun h => s h.2)]
  cases xs with
  | nil => exact (s rfl).elim
  | cons x xs =>
    have h : ¬ x < n := by simpa [initial] using s
    rw [Run.indexed,rank_bad _ _ _ _ _ _ _ _ _ (fun t => h t.2)]
    rfl

end Combinations
end AtgCheck.Zig
