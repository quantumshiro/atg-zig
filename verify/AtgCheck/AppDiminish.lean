import AtgCheck.AppOffers

/-! The common labels may be augmented by redundant columns.
This supplies diminishing returns in the form needed for both
the segment argument and the lift by rank thresholds. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

variable [Fintype R] [LinearOrder R] (p : Price K E)

lemma present_part {A : Family K R E} [LinearOrder A] {B : Family K R E}
    {S : Finset A} (h : full B) (g : B ⊆ A) (hs : ∀ i : A, i ∈ S ↔ i.val ∈ B) :
    spans (select (vec A) S) ∧ cost p B = Φ (select (vec A) S) p (pos A) := by
  let := enumerate B
  have t (i : B) : vec B i ∈ fiber (select (vec A) S) (pos A) (pos B i) := by
    let j : A := ⟨i.val,g i.prop⟩
    have hj := fiber_mem (select (vec A) S) (pos A) j
    rw [show select (vec A) S j = vec B i from if_pos ((hs _).mpr i.prop)] at hj
    exact hj
  refine ⟨spans.fibers h t,fiber_eq _ _ _ _ h _ t ?_⟩
  intro j
  by_cases hj : j ∈ S
  · rw [select,if_pos hj]
    exact avail ((hs j).mp hj)
  rw [select,if_neg hj]
  exact Submodule.zero_mem _

lemma bounded_submodular [LinearOrder C] (m : A ⊆ C) (n : B ⊆ C)
    (h : full (A ∩ B)) :
    cost p (A ∪ B) + cost p (A ∩ B) ≤ cost p A + cost p B := by
  let : DecidableEq C := (inferInstance : LinearOrder C).toDecidableEq
  let U := univ.filter (fun q : C => q.val ∈ A)
  let V := univ.filter (fun q : C => q.val ∈ B)
  have e := present_part p (S := U ∩ V) h (inter_subset_left.trans m) (by simp [U,V])
  have a := present_part p (S := U) (h.mono inter_subset_left) m (by simp [U])
  have b := present_part p (S := V) (h.mono inter_subset_right) n (by simp [V])
  have d := present_part p (S := U ∪ V) ((h.mono inter_subset_left).mono subset_union_left)
    (union_subset m n) (by simp [U,V])
  exact (congrArg₂ HAdd.hAdd d.2 e.2).le.trans
    ((submodular (vec C) (pos C) U V p e.1).trans (congrArg₂ HAdd.hAdd a.2 b.2).ge)

theorem costs_submodular (h : full (A ∩ B)) :
    cost p (A ∪ B) + cost p (A ∩ B) ≤ cost p A + cost p B := by
  let := enumerate ↥(A ∪ B)
  exact bounded_submodular p (C := A ∪ B) subset_union_left subset_union_right h

theorem diminishing (h : full A) (g : A ⊆ B) (C : Family K R E) :
    cost p (B ∪ C) - cost p B ≤ cost p (A ∪ C) - cost p A := by
  have s : A ⊆ B ∩ (A ∪ C) := subset_inter g subset_union_left
  have t := costs_submodular p (h.mono s)
  rw [← union_assoc,union_eq_left.mpr g] at t
  linarith only [t,cost_mono p h s]

lemma redundant (h : full A) (g : ∀ q ∈ B, q.1 ∈ available A q.2) :
    cost p (A ∪ B) = cost p A := by
  refine le_antisymm (cost_le p (h.mono subset_union_left) ?_) (cost_mono p h subset_union_left)
  intro q hq
  exact (mem_union.mp hq).elim avail (g q)

theorem diminishing_cover (h : full A) (g : full B)
    (e : ∀ q ∈ A, q.1 ∈ available B q.2) (C : Family K R E) :
    cost p (B ∪ C) - cost p B ≤ cost p (A ∪ C) - cost p A := by
  have u := diminishing p h (show A ⊆ B ∪ A from subset_union_right) C
  rw [redundant p g e,union_right_comm,redundant p (g.mono subset_union_left)
    (fun q hq => avail_mono subset_union_left _ (e q hq))] at u
  exact u

end AtgCheck.Scored
