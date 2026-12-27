import AtgCheck.RegularDegree

/-! In the source construction degree four always suffices when every
vertex has at most four incident half-edges. A repeated end has first
been split off through a new equality vertex. -/
noncomputable section
namespace AtgCheck.Regular
open Finset
open scoped Classical

variable {n m : ℕ} (u v : Fin n → ℕ)

theorem four (two : 2 ≤ n) (x : ∑ i, u i = m) (y : ∑ i, v i = m)
    (valence : ∀ i, u i + v i ≤ 4) (pair : n=2 → ∀ i, u i + v i=m) :
    Fits u v m 4 := by
  intro i
  have inc := valence i
  refine ⟨by omega,by omega,?_⟩
  unfold deficit
  rcases two.eq_or_lt with h|h
  · have := pair h.symm i
    rw [← h]
    omega
  have count : (∑ j ∈ univ.erase i, (u j + v j)) ≤ (n-1)*4 := by
    have q := sum_le_card_nsmul (univ.erase i) (fun j => u j + v j) 4 (fun j _ => valence j)
    simpa only [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,smul_eq_mul] using q
  have eq := sum_erase_add _ (fun j => u j + v j) (mem_univ i)
  conv_rhs at eq => rw [sum_add_distrib,x,y]
  omega

theorem source (two : 2 ≤ n) (x : ∑ i, u i = m) (y : ∑ i, v i = m)
    (valence : ∀ i, u i + v i ≤ 4) (pair : n=2 → ∀ i, u i + v i=m) :
    ∃ e : Slot (deficit u 4) ≃ Slot (deficit v 4), ∀ p, p.1 ≠ (e p).1 :=
  extend u v x y (four u v two x y valence pair)

end AtgCheck.Regular
