import AtgCheck.AppSwitching

/-! A finite set of common translated endpoint sums realizes the
minimum of the translated supports. No auxiliary vertices are needed. -/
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

variable [Fintype I] (b : I → Pos E) (Q : Finset (Pos E)) {S T : Finset I}

def cap (S : Finset I) : Finset (Pos E) :=
  (univ.biUnion fun i => Q.image (· + b i)).filter (fun q => ∀ i ∈ S, q - b i ∈ Q)

omit [InnerProductSpace ℝ E] in
lemma in_cap {q : Pos E} (hs : S.Nonempty) :
    q ∈ cap b Q S ↔ ∀ i ∈ S, q - b i ∈ Q := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  intro h
  obtain ⟨i,hi⟩ := hs
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,
    mem_image.mpr ⟨_,h i hi,sub_add_cancel _ _⟩⟩,h⟩

omit [InnerProductSpace ℝ E] in
lemma cap_subset (h : S ⊆ T) : cap b Q T ⊆ cap b Q S := by
  intro q hq
  obtain ⟨a,g⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨a,fun i hi => g _ (h hi)⟩

omit [InnerProductSpace ℝ E] in
lemma cap_single (i : I) : cap b Q {i} = Q.image (· + b i) := by
  ext q
  rw [in_cap b Q (singleton_nonempty i),mem_image]
  constructor
  · exact fun h => ⟨_,h i (mem_singleton_self _),sub_add_cancel ..⟩
  rintro ⟨x,hx,rfl⟩
  simpa

lemma cap_le (hQ : Q.Nonempty) {z : E} {q : Pos E} (hq : q ∈ cap b Q S) {i : I} (hi : i ∈ S) :
    pay q z ≤ top hQ z + pay (b i) z := by
  have t := pay_le hQ ((mem_filter.mp hq).2 i hi) z
  have e := pay_add (q - b i) (b i) z
  rw [sub_add_cancel] at e
  exact e.le.trans (add_le_add_left t _)

variable [LinearOrder I] {Q}

lemma cap_hit (h : Switches b (edges I) Q) {i : I} (hi : i ∈ S)
    (z : E) (hmin : ∀ j ∈ S, pay (b i) z ≤ pay (b j) z) :
    ∃ q ∈ cap b Q S, pay q z = top h.zonotope.ne z + pay (b i) z := by
  obtain ⟨x,_,e,g⟩ := switch_all b h i z
  refine ⟨x + b i,(in_cap b Q ⟨i,hi⟩).mpr ?_,by rw [pay_add,e]⟩
  intro j hj
  rw [add_sub_assoc]
  exact g j (hmin _ hj)

lemma cap_ne (h : Switches b (edges I) Q) (hs : S.Nonempty) : (cap b Q S).Nonempty := by
  obtain ⟨i,hi,lo⟩ := exists_min_image S (fun j => pay (b j) 0) hs
  obtain ⟨q,hq,_⟩ := cap_hit b h hi 0 lo
  exact ⟨q,hq⟩

theorem cap_support (h : Switches b (edges I) Q) (hs : S.Nonempty) (z : E) :
    top (cap_ne b h hs) z = top h.zonotope.ne z + S.inf' hs (fun i => pay (b i) z) := by
  obtain ⟨i,hi,e⟩ := exists_mem_eq_inf' hs (fun i => pay (b i) z)
  obtain ⟨q,hq,t⟩ := cap_hit b h hi z (fun j hj => e.ge.trans (inf'_le _ hj))
  obtain ⟨u,hu,g⟩ := top_at (cap_ne b h hs) z
  rw [e]
  exact le_antisymm (g.le.trans (cap_le b Q h.zonotope.ne hu hi)) (t.ge.trans (pay_le _ hq z))

end AtgCheck.Scored
