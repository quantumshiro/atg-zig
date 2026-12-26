import AtgCheck.AppBasisScore

/-! Utility facts for finite support values in the direction (z,1). -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

open scoped RealInnerProductSpace
open MeasureTheory
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp] lemma pay_add (x y : Pos E) (z : E) : pay (x+y) z = pay x z + pay y z := by
  simp [pay,inner_add_right]; ring

@[simp] lemma pay_zero (z : E) : pay 0 z = 0 := by simp [pay]

lemma pay_le (hs : s.Nonempty) {q : Pos E} (h : q ∈ s) (z : E) : pay q z ≤ top hs z :=
  le_sup' (fun q => pay q z) h

lemma top_at (hs : s.Nonempty) (z : E) : ∃ q ∈ s, top hs z = pay q z :=
  exists_mem_eq_sup' hs (fun q => pay q z)

lemma top_mono (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t) (z : E) :
    top hs z ≤ top ht z := by
  obtain ⟨q,hq,e⟩ := top_at hs z
  rw [e]; exact pay_le ht (h hq) z

lemma top_mink (hs : s.Nonempty) (ht : t.Nonempty) (z : E) :
    top (mink_ne hs ht) z = top hs z + top ht z := by
  apply le_antisymm
  · obtain ⟨q,hq,e⟩ := top_at (mink_ne hs ht) z
    obtain ⟨x,hx,y,hy,rfl⟩ := mink_mem.mp hq
    rw [e,pay_add]
    exact add_le_add (pay_le hs hx z) (pay_le ht hy z)
  obtain ⟨x,hx,e⟩ := top_at hs z
  obtain ⟨y,hy,f⟩ := top_at ht z
  rw [e,f,← pay_add]
  exact pay_le _ (mink_mem.mpr ⟨x,hx,y,hy,rfl⟩) z

lemma top_union (hs : s.Nonempty) (ht : t.Nonempty) (z : E) :
    top (hs.mono (subset_union_left (s₂ := t))) z = max (top hs z) (top ht z) := by
  apply le_antisymm
  · obtain ⟨q,hq,e⟩ := top_at (hs.mono (subset_union_left (s₂ := t))) z
    rw [e]
    exact (mem_union.mp hq).elim (fun g => le_max_of_le_left (pay_le hs g z))
      (fun g => le_max_of_le_right (pay_le ht g z))
  exact max_le (top_mono hs _ subset_union_left z) (top_mono ht _ subset_union_right z)

@[simp] lemma top_pair (a b : Pos E) (z) :
    top (insert_nonempty a {b}) z = max (pay a z) (pay b z) := by simp [top]

@[simp] lemma top_point (a : Pos E) (z) : top (single a) z = pay a z := by simp [top]

variable [MeasurableSpace E] {ν : Measure E}

lemma int_pay (h : Logistic ν) (q : Pos E) : Integrable (pay q) ν := by
  let := h.prob
  exact (h.moment.inner_const q.1).add (integrable_const _)

lemma int_top (h : Logistic ν) (hs : s.Nonempty) : Integrable (top hs) ν := by
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | insert x s _ ih =>
    by_cases ne : s.Nonempty
    · have eq : top hs = pay x ⊔ top ne := by
        funext z; simp [top,sup'_insert ne]
      rw [eq]
      exact (int_pay h x).sup (ih ne)
    obtain rfl := not_nonempty_iff_eq_empty.mp ne
    rw [show top hs = pay x from funext (top_point x)]
    exact int_pay h x

end AtgCheck.Scored
