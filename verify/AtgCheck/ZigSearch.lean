import AtgCheck.ZigSearchStep

/-! Total correctness of the inner search. Empty groups of choices
are skipped without any assumption that the source input itself has
small coordinates. The selected block is nonempty. -/
namespace AtgCheck.Zig
open Kernels
namespace Combinations
variable {p n l i j k x y : ℕ} {xs ys : List ℕ}
variable {a : ℕ} {bs : Buffer ℕ}

def Selected (n l k i x j : ℕ) : Prop :=
  l ≤ x ∧ x < n ∧ j < block n x k ∧ i = skip n l (k+1) x + j

theorem seek (hp : 0 < p) (hw : p ≤ 64) (hn : Fits p n)
    (hb : bs.length = a + (k+1)) (cap : ℕ) (f : Imports) (base : ℕ)
    (l i fuel : ℕ) (budget : n-l ≤ fuel) (fits : Fits p ((n-l).choose (k+1)))
    (hi : i < (n-l).choose (k+1)) :
    ∃ x j, Selected n l k i x j ∧
      Run.repeatWhile (fun _ => .ok true) (searchIter.exec p cap (Choose.link p cap f))
        (searchInc.exec p cap (Choose.link p cap f)) fuel (a,l,i,n,base,bs,()) =
          Run.pure (a,x,j,n,base,bs,()) := by
  induction fuel generalizing l i with
  | zero =>
    have e : n-l = 0 := by omega
    simp [e] at hi
  | succ fuel ih =>
    have hl : l < n := by
      by_contra q
      simp [Nat.sub_eq_zero_of_le (le_of_not_gt q)] at hi
    have part : (n-l).choose (k+1) = block n l k + (n-(l+1)).choose (k+1) := partition hl k
    have hf : Fits p (block n l k) := lt_of_le_of_lt (by omega) fits
    rw [Run.repeatWhile_true (fun _ : Store SubsetIter => .ok true) _ _ rfl,search_step hp hw hn hl hb hf]
    by_cases q : i < block n l k
    · refine ⟨l,i,⟨le_rfl,hl,q,by simp [skip]⟩,?_⟩
      rw [if_pos q]
      rfl
    have fh : Fits p ((n-(l+1)).choose (k+1)) := lt_of_le_of_lt (by omega) fits
    obtain ⟨x,j,⟨hx,hxn,hj,hij⟩,exec⟩ := ih (l+1) (i-block n l k)
      (by omega) fh (by omega)
    refine ⟨x,j,⟨by omega,hxn,hj,?_⟩,?_⟩
    · have t := first_le (n := n) hx (k+1)
      unfold skip at *
      omega
    rw [if_neg q,Run.step_next]
    simp only [search_advance hp hn hl,Run.bind_next]
    exact exec

end Combinations
end AtgCheck.Zig
