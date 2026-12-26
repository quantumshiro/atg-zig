import AtgCheck.PlaneGrouped

/-! Symbolic spot checks of a signed borrow across an arbitrary gap.
The kernel never unfolds the huge integer in the conclusion. -/
namespace AtgCheck.Planes
open Finset
variable {h j i k n x : ℕ}

def pair (m : ℕ) (k : ℕ) : ℤ :=
  if k = 0 then -1 else if k=m then 1 else 0

lemma pair_value {m : ℕ} (p : 0<m) : value (pair m) (m+1) = (2:ℤ)^m - 1 := by
  rw [value,sum_range_succ]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr p)]
  · simp [pair,p.ne',sub_eq_add_neg,add_comm]
  · intro k hk ne
    simp [pair,ne,(mem_range.mp hk).ne]

theorem gap_digit {m : ℕ} (p : 0 < i) (q : i < m) : signed ((2:ℤ)^m - 1) i = 1 := by
  have m0 := (p.trans q).ne'
  have hd : Regular (pair m) := by
    intro k
    simp only [pair]
    split_ifs <;> decide
  have top : pair m m = 1 := by simp [pair,m0]
  have zero : aligned (pair m) 1 0 = -1 := by simp [aligned,pair]
  have e : ∀ k : ℕ, 0 < k → k < i → aligned (pair m) 1 k=0 :=
    fun k hk h => by simp [aligned,pair,hk.ne',(h.trans q).ne]
  have b := previous p (show aligned (pair m) 1 0 ≠ 0 by rw [zero];decide) e
  rw [← pair_value (p.trans q),read hd (by rw [top];decide) q.le,top,lookup,bit,b]
  simp [aligned,pair,p.ne',q.ne]

end AtgCheck.Planes
