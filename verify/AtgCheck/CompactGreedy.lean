import AtgCheck.CompactPeel

/-! A scan in any fixed order gives a maximal partial matching. If
the unmatched vertices had large collective reach, some greedy
assignment would still be available. -/
noncomputable section
namespace AtgCheck.Compact
open scoped Classical
open Finset
variable {n m d c M t a b : ℕ}

structure Scan (f : Table n m d) (s left : Finset (Fin n)) (g : Fin n → Fin m) : Prop where
  sub : left ⊆ s
  ok : Matches f (s \ left) g
  stopped : ∀ i ∈ left, ∀ j, f i j ∈ (s \ left).image g

theorem scan (f : Table n m d) (hd : 0 < d) (s : Finset (Fin n)) :
    ∃ left g, Scan f s left g := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, fun i => f i ⟨0,hd⟩, by constructor <;> simp [Matches]⟩
  | @insert i s hi ih =>
    obtain ⟨l,g,p⟩ := ih
    have away : i ∉ l := fun h => hi (p.sub h)
    by_cases free : ∃ j, f i j ∉ (s \ l).image g
    · obtain ⟨j,openj⟩ := free
      let h := Function.update g i (f i j)
      have same : ∀ k ∈ s, h k = g k :=
        fun k hk => Function.update_of_ne (ne_of_mem_of_not_mem hk hi) ..
      have image : (s \ l).image h = (s \ l).image g :=
        image_congr (fun k hk => same k (mem_sdiff.mp hk).1)
      have old : Set.InjOn h ↑(s \ l) := by
        intro k hk v hv eq
        apply p.ok.1 hk hv
        rw [← same k (mem_sdiff.mp hk).1,← same v (mem_sdiff.mp hv).1,eq]
      have add : insert i s \ l = insert i (s \ l) := by
        ext k
        by_cases e : k=i
        · simp [e,away]
        simp [e]
      refine ⟨l,h,p.sub.trans (subset_insert _ _),?_,?_⟩
      · rw [add]
        refine ⟨?_,?_⟩
        · rw [coe_insert,Set.injOn_insert (by simp [hi])]
          refine ⟨old,?_⟩
          rw [← coe_image,image,mem_coe]
          simpa only [h,Function.update_self] using openj
        intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact ⟨j,Function.update_self ..⟩
        rw [same k (mem_sdiff.mp hk).1]
        exact p.ok.2 k hk
      intro k hk u
      rw [add,image_insert,image]
      exact mem_insert_of_mem (p.stopped _ hk u)
    push Not at free
    have add : insert i s \ insert i l = s \ l := by
      ext k
      by_cases e : k=i <;> simp [e,hi]
    refine ⟨insert i l,g,insert_subset (mem_insert_self ..) (p.sub.trans (subset_insert _ _)),?_,?_⟩
    · rw [add]
      exact p.ok
    intro k hk j
    rw [add]
    rcases mem_insert.mp hk with rfl|hk
    · exact free j
    exact p.stopped _ hk j

def Reaches (f : Table n m d) (t k : ℕ) :=
  ∀ s : Finset (Fin n), s.card = t+1 → k-(t+1) < (nb f s).card

theorem Scan.few {f : Table n m d} {s left : Finset (Fin n)} {g : Fin n → Fin m}
    {k : ℕ} (p : Scan f s left g) (small : s.card ≤ k) (h : Reaches f t k) :
    left.card ≤ t := by
  by_contra! bad
  obtain ⟨v,_,sub,e⟩ := exists_subsuperset_card_eq (empty_subset left)
    (show (∅ : Finset (Fin n)).card ≤ t+1 by simp) bad
  have covered : nb f v ⊆ (s \ left).image g := by
    intro u hu
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hj
    exact p.stopped i (sub hi) j
  have le : (s \ left).card ≤ k-(t+1) := by
    rw [card_sdiff_of_subset p.sub]
    omega
  exact (h v e).not_ge ((card_le_card covered).trans (card_image_le.trans le))

end AtgCheck.Compact
