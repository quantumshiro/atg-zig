import AtgCheck.ZigCombinationEquiv

/-! Lexicographic successor. Scan left past a terminal suffix,
increase the rightmost movable entry and replace the suffix by the
least possible one. The rank increases by exactly one. -/
namespace AtgCheck.Zig
open Kernels
namespace Combinations
variable {p n l i j k x y : ℕ} {xs ys : List ℕ}

def last (n k : ℕ) := List.range' (n-k) k

@[simp] lemma last_length (n k : ℕ) : (last n k).length = k := by simp [last]

lemma last_cons (h : k+1 ≤ n) :
    last n (k+1) = (n-(k+1)) :: last n k := by
  rw [last,List.range'_succ,last,show n-(k+1)+1 = n-k by omega]

theorem first_rank (h : l+k ≤ n) :
    Good n l (List.range' l k) ∧ rank n l (List.range' l k) = 0 := by
  induction k generalizing l with
  | zero => exact ⟨trivial,rfl⟩
  | succ k ih =>
    obtain ⟨g,w⟩ := ih (l := l+1) (by omega)
    rw [List.range'_succ]
    exact ⟨⟨le_rfl,by omega,g⟩,by rw [rank,w]; simp [skip]⟩

theorem last_rank (h : l+k ≤ n) :
    Good n l (last n k) ∧ rank n l (last n k) + 1 = (n-l).choose k := by
  induction k generalizing l with
  | zero => exact ⟨trivial,by simp [last,rank]⟩
  | succ k ih =>
    have e : n-(k+1)+1 = n-k := by omega
    obtain ⟨g,w⟩ := ih (l := n-k) (by omega)
    rw [last_cons (by omega)]
    refine ⟨⟨by omega,by omega,by rwa [e]⟩,?_⟩
    rw [rank,e,last_length,add_assoc,w,skip,show n-(n-(k+1)) = k+1 by omega,
      show n-(n-k) = k by omega,Nat.choose_self,Nat.choose_self]
    have pos := Nat.choose_pos (show k+1 ≤ n-l by omega)
    omega

lemma pivot_bound (ls : List ℕ) (g : Good n l (ls ++ x::last n k)) :
    x ≤ n-(k+1) := by
  induction ls generalizing l with
  | nil =>
    have w := g.2.2.length_bound
    rw [last_length] at w
    have := g.2.1
    omega
  | cons _ _ ih => exact ih g.2.2

theorem pivot (ls : List ℕ) (g : Good n l (ls ++ x::last n k))
    (hx : x < n-(k+1)) :
    let ys := ls ++ (x+1)::List.range' (x+2) k
    Good n l ys ∧ ys.length = (ls ++ x::last n k).length ∧
      rank n l ys = rank n l (ls ++ x::last n k) + 1 := by
  induction ls generalizing l with
  | nil =>
    rw [List.nil_append,Good] at g
    obtain ⟨a,b,_⟩ := g
    obtain ⟨gf,rf⟩ := first_rank (l := x+2) (k := k) (n := n) (by omega)
    have rl := (last_rank (l := x+1) (k := k) (n := n) (by omega)).2
    refine ⟨⟨by omega,by omega,gf⟩,by simp,?_⟩
    simp only [List.nil_append,rank,List.length_range',last_length,rf,add_zero,add_assoc,rl]
    have e := partition b k
    have t := first_le (n := n) a (k+1)
    unfold skip
    omega
  | cons i ls ih =>
    rw [List.cons_append,Good] at g
    obtain ⟨gg,w,r⟩ := ih g.2.2
    exact ⟨⟨g.1,g.2.1,gg⟩,congrArg Nat.succ w,
      by rw [List.cons_append,List.cons_append,rank,rank,w,r,add_assoc]⟩

end Combinations
end AtgCheck.Zig
