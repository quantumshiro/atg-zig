import AtgCheck.ChainExecution

/-! Conditioning on supported shared bits. The equivalence splits any
number of forced coordinates from the remaining assignments. -/
namespace AtgCheck.Chain
open Finset
open scoped Classical

variable {W I F V : Type} [Fintype W] [Fintype I] [Fintype F] [Fintype V]
  (split : (F → Bool) × V ≃ W) (fixed : F → Bool)
  (before : W → I → ℤ) (after : V → I → ℤ)
  (support : ∀ i : F, ∃ s : I, ∀ f v, before (split (f,v)) s ≠ 0 → f i = fixed i)
  (slices : ∀ v s, after v s = before (split (fixed,v)) s)

include support slices in
theorem freeze_sum {M : Type} [AddCommMonoid M] (observe : ℤ → M) (hz : observe 0 = 0) :
    (∑ w, observe (∏ i, before w i)) = ∑ v, observe (∏ i, after v i) := by
  rw [← Equiv.sum_comp split, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single fixed]
  · simp only [slices]
  · intro f h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    obtain ⟨s, hs⟩ := support j
    apply sum_eq_zero
    intro v _
    have hzero : before (split (f,v)) s = 0 := by
      by_contra hn
      exact hj (hs f v hn)
    rw [prod_eq_zero (mem_univ s) hzero, hz]

include support slices in
theorem Run.freeze {e : ℤ} {x : Output}
    (rest : Run e (∑ v, ∏ i, after v i) x) :
    Run e (∑ w, ∏ i, before w i) x := by
  have h := freeze_sum split fixed before after support slices id rfl
  simp only [id] at h
  exact h.symm ▸ rest

include support slices in
theorem freeze_paths :
    (∑ w, (∏ i, before w i).natAbs) = ∑ v, (∏ i, after v i).natAbs :=
  freeze_sum split fixed before after support slices Int.natAbs rfl

end AtgCheck.Chain
