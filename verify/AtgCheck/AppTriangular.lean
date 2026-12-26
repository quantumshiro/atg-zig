import AtgCheck.AppLower

/-! Equality on every active sector of the diagonal list. This gives
the comparison used after the two-copy shear. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable [Fintype I] [LinearOrder I] [Fintype R] [LinearOrder R]
  (v w d : Columns K I R)

lemma lower_sector {k : Degree (Twice I)} (h : Live (determinant (block (two v w))) n k) :
    (sector (determinant (lower v w d)) k : Sheet (Twice I) n → K)
      = sector (determinant (block (two v w))) k := by
  have g : Live (determinant w) n (group k true) :=
    (direct_live (n := n) (two v w) (group k)).mp h true
  funext s
  by_cases e : degree s = k
  · subst k
    rw [sector,sector,if_pos rfl,if_pos rfl]
    by_cases good : ∀ a j, hammingWeight (group (row s a) j) = Fintype.card R
    · simp only [signed,fun a => lower_det v w d (row s a) (good a)]
    have zero : signed (determinant (lower v w d)) s = 0 :=
      not_ne_iff.mp fun nz => good (lower_complete v w d s nz (degree_total w g))
    have zero' : signed (determinant (block (two v w))) s = 0 :=
      not_ne_iff.mp fun nz => good (fun a => block_size _ _ ((determinant_ne ..).mp
        ((signed_ne ..).mp nz a)))
    rw [zero,zero']
  simp [sector,e]

lemma two_spans (hv : spans v) (hw : spans w) : spans (block (two v w)) :=
  block_spans _ (by intro j; cases j; exact hv; exact hw)

lemma lower_spans (hv : spans v) (hw : spans w) : spans (lower v w d) := by
  let u := determinant (block (two v w))
  obtain ⟨b,hb⟩ := tables_ne u ((spanning _).mpr (two_spans _ _ hv hw)) 1
  have h : Live (determinant (block (two v w))) 1 (lift b) := (mem_filter.mp hb).2
  have l : Live (determinant (lower v w d)) 1 (lift b) := by
    unfold Live
    rw [lower_sector v w d h]
    exact h
  obtain ⟨s,_,hs⟩ := (nonzero_sector ..).mp l
  exact basis_spans _ (hs 0)

variable (p : Price K E) (a b : I → Pos E)

lemma two_sum (hv : spans v) (hw : spans w) :
    Φ (block (two v w)) p (both a b) = Φ v p a + Φ w p b := by
  rw [both,direct_sum _ _ _ (by intro j; cases j; exact hv; exact hw),Fintype.sum_bool]
  exact add_comm _ _

theorem triangular (hv : spans v) (hw : spans w) :
    Φ v p a + Φ w p b ≤ Φ (lower v w d) p (both a b) := by
  rw [← two_sum _ _ _ _ _ hv hw]
  apply le_of_tendsto_of_tendsto (amount_limit _ _ _ (two_spans _ _ hv hw))
    (amount_limit _ _ _ (lower_spans _ _ d hv hw))
  filter_upwards with n
  apply div_le_div_of_nonneg_right _ (by positivity)
  let x l := (both a b l).1
  let t l := (both a b l).2
  obtain ⟨k,h,e⟩ := best _ p x t ((spanning _).mpr (two_spans _ _ hv hw)) n
  have hl : Live (determinant (lower v w d)) n k := by
    unfold Live
    rw [lower_sector v w d h]
    exact h
  refine e.le.trans (le_trans ?_ (le_maximum _ p x t hl))
  rw [value,value,object,object,lower_sector v w d h]

end AtgCheck.Scored
