import AtgCheck.FeedbackTiles

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace RAM
open Memory Tiles
variable {a b : ℕ} {S A D : Type} [Zero D] [LinearOrder A] [LinearOrder D]
  (r : RAM S A D (a+b))

abbrev Traffic (A D : Type) (a b : ℕ) := Passes (a+b) → Cell a b → Row A D (a+b)

def tiled (v : Trace S A D (a+b)) (z : Traffic A D a b) :=
  v.1 0 = r.initial ∧
  (∀ i : Tick (a+b), v.1 i.succ = (r.step i (v.1 i.castSucc) (v.2.1 i)).1) ∧
  checked (rows (r.addr v.1) v.2.1 (r.written v.1 v.2.1)) v.2.2 z ∧
  adjacent (v.2.2 (Fin.last _))

theorem tiled_iff (v : Trace S A D (a+b)) (z : Traffic A D a b) :
    r.tiled v z ↔ r.verifies v ∧ z = fun i => v.2.2 i.castSucc ∘ rank a b := by
  rw [tiled,whole,verifies,valid,Batcher.eq_logbook_iff]
  tauto

theorem tiled_unique : ∃! w : Trace S A D (a+b) × Traffic A D a b, r.tiled w.1 w.2 := by
  refine ⟨⟨r.record,fun i => r.record.2.2 i.castSucc ∘ rank a b⟩,
    (r.tiled_iff _ _).mpr ⟨r.complete,rfl⟩,?_⟩
  rintro ⟨v,z⟩ h
  obtain ⟨hv,rfl⟩ := (r.tiled_iff v z).mp h
  rw [r.sound hv]

/-- Each pass has at most one outgoing and one incoming vector. -/
theorem exchanges (a b width : ℕ) :
    2 * (Batcher.layers (a+b)).length * 2^b * width ≤ 2 * (a+b)^2 * 2^b * width := by
  gcongr
  exact Batcher.length_layers _

end RAM

/-! A nonempty piece is identified by its first position.
Cutting at message, dense output, tile or processor boundaries
uses the same union-of-intervals argument. -/

namespace Cuts
variable {n : ℕ}

/-- Every incoming position belongs to exactly one piece determined
by the most recent cut. -/
def Covers (s : Finset (Fin n)) := ∀ i : Fin n, ∃ j ∈ s, j ≤ i

def part (s : Finset (Fin n)) (i j : Fin n) :=
  j ∈ s ∧ j ≤ i ∧ ∀ k ∈ s, k ≤ i → k ≤ j

theorem unique {s : Finset (Fin n)} (h : Covers s) (i : Fin n) :
    ∃! j, part s i j := by
  obtain ⟨k,hk,le⟩ := h i
  let u := s.filter (· ≤ i)
  have ne : u.Nonempty := ⟨k,mem_filter.mpr ⟨hk,le⟩⟩
  have b := mem_filter.mp (u.max'_mem ne)
  have d (j) (a : j ∈ s) (c : j ≤ i) := le_max' u j (mem_filter.mpr ⟨a,c⟩)
  exact ⟨_,⟨b.1,b.2,d⟩,fun j g => le_antisymm (d j g.1 g.2.1) (g.2.2 _ b.1 b.2)⟩

theorem split {s t : Finset (Fin n)} (h : Covers s) :
    (s ∪ t).card ≤ s.card+t.card ∧ ∀ i, ∃! j, part (s ∪ t) i j := by
  refine ⟨card_union_le _ _,unique ?_⟩
  intro i
  obtain ⟨k,e,l⟩ := h i
  exact ⟨k,mem_union_left _ e,l⟩

theorem refines {s t : Finset (Fin n)} {i j k : Fin n}
    (p : part (s ∪ t) i j) (q : part s i k) : part s j k :=
  ⟨q.1,p.2.2 k (mem_union_left _ q.1) q.2.1,fun x h l => q.2.2 x h (l.trans p.2.1)⟩

end Cuts
end AtgCheck.Feedback
