import AtgCheck.AppStages

/-! If S raises the current strict-superset support, its weights
strictly exceed those outside S. In this case every earlier support
is already bounded by the strict-superset support. -/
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

variable [Fintype I] {b : I → Pos E} {Q : Finset (Pos E)} {S T : Finset I}
  {F : Finset (Finset I)}

variable [LinearOrder I] (h : Step F S) (g : Switches b (edges I) Q)

def weights (b : I → Pos E) (z : E) (i : I) := pay (b i) z

def gap (z : E) := max (top (region_ne h.prev g S) z) (top (cap_ne b g h.ne) z) -
    top (region_ne h.prev g S) z

lemma gap_sep {z : E} (a : top (region_ne h.prev g S) z < top (cap_ne b g h.ne) z) :
    Separates (weights b z) S := by
  intro i hi j hj
  by_contra! bad
  obtain ⟨k,hk,lo⟩ := exists_min_image S (weights b z) h.ne
  have hs := h.super (ssubset_insert hj)
  have low (l) (hl : l ∈ insert j S) : pay (b k) z ≤ pay (b l) z := by
    rcases mem_insert.mp hl with rfl|hl
    · exact (lo i hi).trans bad
    exact lo l hl
  obtain ⟨x,hx,t⟩ := cap_hit b g (mem_insert_of_mem hk) z low
  obtain ⟨q,hq,e⟩ := top_at (cap_ne b g h.ne) z
  have p := pay_le (region_ne h.prev g S) (in_region.mpr ⟨_,hs,subset_insert _ _,hx⟩) z
  rw [t] at p
  exact a.not_ge (e.le.trans ((cap_le b Q g.zonotope.ne hq hk).trans p))

lemma outside_bound {z : E} (a : Separates (weights b z) S) {j : I} (hj : j ∉ S) :
    top g.zonotope.ne z + pay (b j) z ≤ top (region_ne h.prev g S) z := by
  have hs := h.super (ssubset_insert hj)
  have low (l) (hl : l ∈ insert j S) : pay (b j) z ≤ pay (b l) z := by
    rcases mem_insert.mp hl with rfl|hl
    · exact le_rfl
    exact (a l hl j hj).le
  obtain ⟨x,hx,t⟩ := cap_hit b g (mem_insert_self ..) z low
  rw [← t]
  exact pay_le _ (in_region.mpr ⟨_,hs,subset_insert _ _,hx⟩) z

lemma earlier_eq {z : E} (a : Separates (weights b z) S) (sub : T ⊆ S) :
    top (region_ne h.prev g T) z = top (region_ne h.prev g S) z := by
  refine le_antisymm ?_ (top_mono _ _ (wider sub) z)
  obtain ⟨q,hq,e⟩ := top_at (region_ne h.prev g T) z
  obtain ⟨U,hU,_,gq⟩ := in_region.mp hq
  obtain ⟨j,hj,l⟩ := not_subset.mp (h.not_sub hU)
  exact e.le.trans ((cap_le b Q g.zonotope.ne gq hj).trans (outside_bound h g a l))

lemma gap_same (sub : T ⊆ S) (z : E) :
    max (top (region_ne h.prev g T) z) (top (cap_ne b g h.ne) z)
      - top (region_ne h.prev g T) z = gap h g z := by
  unfold gap
  rcases lt_or_ge (top (region_ne h.prev g S) z) (top (cap_ne b g h.ne) z) with e|e
  · rw [earlier_eq h g (gap_sep h g e) sub]
  have t := top_mono (region_ne h.prev g S) (region_ne h.prev g T) (wider sub) z
  rw [max_eq_left (e.trans t),max_eq_left e,sub_self,sub_self]

lemma gap_or (z : E) : gap h g z = 0 ∨ Separates (weights b z) S := by
  rcases lt_or_ge (top (region_ne h.prev g S) z) (top (cap_ne b g h.ne) z) with e|e
  · exact Or.inr (gap_sep h g e)
  exact Or.inl (by rw [gap,max_eq_left e,sub_self])

lemma region_increase (z : E) (i : I) :
    top (region_ne h.next g {i}) z =
      top (region_ne h.prev g {i}) z + if i ∈ S then gap h g z else 0 := by
  have eq := region_step b Q F S i
  by_cases hi : i ∈ S
  · rw [if_pos hi] at eq ⊢
    have t := gap_same h g (singleton_subset_iff.mpr hi) z
    rw [← top_union (region_ne h.prev g {i}) (cap_ne b g h.ne)] at t
    rw [← t,add_sub_cancel]
    congr 1
  rw [if_neg hi,union_empty] at eq
  rw [if_neg hi,add_zero]
  congr 1

end AtgCheck.Scored
