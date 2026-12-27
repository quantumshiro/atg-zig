import AtgCheck.HistogramSix
import AtgCheck.TaskTruth

/-! Evaluate a bounded local table for a histogram. An auxiliary binary
index ranges over a power of two. A distinct Boolean witness activates
each product. Invalid indices are rejected before the signed digit. -/
noncomputable section
namespace AtgCheck.Motif.Select
open Finset Tasks
open scoped Classical

variable {I J : Type}

def enabled (u : Prop) (v : ℤ) : ℤ :=
  Planes.signed (∑ z : Bool, (if (z = true ↔ u) then 1 else 0) *
    (if z then v else 1)) 0

theorem switch (u : Prop) {v : ℤ} (h : unit v) :
    enabled u v = if u then v else 1 := by
  by_cases t : u
  · simp [enabled,t,Truth.low h]
  · simp [enabled,t]
    decide

variable [Fintype I] [Fintype J]
def index (id : I ↪ J) (r : I → ℤ) :=
  ∑ j, if j ∈ Set.range id then ∏ i, enabled (id i = j) (r i) else 0

lemma lookup (id : I ↪ J) (r : I → ℤ) (h : ∀ i, unit (r i)) :
    index id r = ∑ i, r i := by
  unfold index
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => id i) ?_ (fun _ _ _ _ e => id.injective e) ?_ ?_
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,i,rfl⟩
  · intro j hj
    obtain ⟨i,rfl⟩ := (mem_filter.mp hj).2
    exact ⟨i,mem_univ _,rfl⟩
  · intro i _
    rw [prod_eq_single i]
    · rw [switch _ (h i),if_pos rfl]
    · intro k _ hne
      rw [switch _ (h k),if_neg (fun e => hne (id.injective e))]
    · simp

omit [Fintype J] in
lemma exclusive (r : I → ℤ) (h : ∀ i, unit (r i))
    (exclusive : ∀ a b, r a ≠ 0 → r b ≠ 0 → a = b) :
    unit (∑ i, r i) := by
  by_cases some : ∃ a, r a ≠ 0
  · obtain ⟨a,ha⟩ := some
    rw [sum_eq_single a]
    · exact h a
    · intro b _ hne
      exact by_contra fun hb => hne (exclusive b a hb ha)
    · simp
  push Not at some
  simp [some,unit]

theorem signed_index (id : I ↪ J) (r : I → ℤ) (h : ∀ i, unit (r i))
    (single : ∀ a b, r a ≠ 0 → r b ≠ 0 → a = b) :
    Planes.signed (index id r) 0 = ∑ i, r i := by
  rw [lookup id r h]
  exact Truth.low (exclusive r h single)

end AtgCheck.Motif.Select
