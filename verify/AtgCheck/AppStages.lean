import AtgCheck.AppCaps

/-! A stage consists of an upward closed collection of nonempty
subsets including the whole list. Each input has the union of all
regions already supplied for that input. -/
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

structure Stage (F : Finset (Finset I)) : Prop where
  root : univ ∈ F
  valid : ∀ T ∈ F, T.Nonempty
  up : ∀ T ∈ F, ∀ U, T ⊆ U → U ∈ F

section
variable [DecidableEq I]

structure Step (F : Finset (Finset I)) (S : Finset I) : Prop where
  prev : Stage F
  next : Stage (insert S F)
  fresh : S ∉ F

lemma Step.ne (h : Step F S) : S.Nonempty := h.next.valid S (mem_insert_self ..)

lemma Step.super (h : Step F S) {T : Finset I} (g : S ⊂ T) : T ∈ F :=
  (mem_insert.mp (h.next.up _ (mem_insert_self ..) _ g.1)).resolve_left g.ne.symm

lemma Step.not_sub (h : Step F S) (g : T ∈ F) : ¬ T ⊆ S :=
  fun e => h.fresh (h.prev.up T g S e)

lemma Stage.remove (h : Stage F) (ne : F ≠ {univ}) :
    ∃ S ∈ F, Step (F.erase S) S := by
  obtain ⟨s,hs,least⟩ := exists_min_image F card ⟨_,h.root⟩
  have e : s ≠ univ := by
    rintro rfl
    apply ne
    ext t
    rw [mem_singleton]
    exact ⟨fun g => (eq_of_subset_of_card_le (subset_univ t) (least t g)),fun k => k.symm ▸ h.root⟩
  refine ⟨s,hs,⟨mem_erase.mpr ⟨e.symm,h.root⟩,
    fun t g => h.valid t (mem_erase.mp g).2,?_⟩,by rwa [insert_erase hs],notMem_erase _ _⟩
  intro t ht u tu
  obtain ⟨nt,g⟩ := mem_erase.mp ht
  refine mem_erase.mpr ⟨fun eq => nt ?_,h.up _ g _ tu⟩
  subst u
  exact eq_of_subset_of_card_le tu (least t g)

end

def allStages (I : Type) [Fintype I] := univ.filter (fun s : Finset I => s.Nonempty)

lemma all_stage [Nonempty I] : Stage (allStages I) := by
  refine ⟨mem_filter.mpr ⟨mem_univ _,univ_nonempty⟩,fun _ h => (mem_filter.mp h).2,?_⟩
  exact fun _ h _ e => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.mono e⟩

def region (b : I → Pos E) (Q : Finset (Pos E)) (F : Finset (Finset I)) (S : Finset I) :=
  (F.filter (S ⊆ ·)).biUnion (cap b Q)

omit [InnerProductSpace ℝ E] in
lemma in_region {x : Pos E} :
    x ∈ region b Q F S ↔ ∃ T ∈ F, S ⊆ T ∧ x ∈ cap b Q T := by
  simp only [region,mem_biUnion,mem_filter,and_assoc]

omit [InnerProductSpace ℝ E] in
lemma wider (h : S ⊆ T) : region b Q F T ⊆ region b Q F S := by
  intro x hx
  obtain ⟨U,hU,g,t⟩ := in_region.mp hx
  exact in_region.mpr ⟨U,hU,h.trans g,t⟩

omit [InnerProductSpace ℝ E] in
lemma region_root (h : Stage F) : cap b Q univ ⊆ region b Q F S :=
  fun _ g => in_region.mpr ⟨univ,h.root,subset_univ _,g⟩

omit [InnerProductSpace ℝ E] in
lemma region_base (b : I → Pos E) (Q : Finset (Pos E)) (S : Finset I) :
    region b Q {univ} S = cap b Q univ := by ext; simp [in_region]

omit [InnerProductSpace ℝ E] in
lemma region_last (b : I → Pos E) (Q : Finset (Pos E)) (i : I) :
    region b Q (allStages I) {i} = Q.image (· + b i) := by
  rw [← cap_single]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨T,_,g,h⟩ := in_region.mp hx
    exact cap_subset b Q g h
  exact fun _ h => in_region.mpr ⟨{i},by simp [allStages],Subset.rfl,h⟩

omit [InnerProductSpace ℝ E] in
lemma region_step [DecidableEq I] (b : I → Pos E) (Q : Finset (Pos E)) (F : Finset (Finset I))
    (S : Finset I) (i : I) :
    region b Q (insert S F) {i} = region b Q F {i} ∪ (if i ∈ S then cap b Q S else ∅) := by
  ext x
  simp only [in_region,mem_insert,mem_union]
  by_cases e : i ∈ S
  · rw [if_pos e]
    constructor
    · rintro ⟨T,rfl|g,h⟩
      · exact .inr h.2
      exact .inl ⟨T,g,h⟩
    rintro (⟨T,g,h⟩ | h)
    · exact ⟨T,.inr g,h⟩
    exact ⟨S,.inl rfl,singleton_subset_iff.mpr e,h⟩
  rw [if_neg e]
  constructor
  · rintro ⟨T,rfl|g,h⟩
    · exact (e (singleton_subset_iff.mp h.1)).elim
    exact .inl ⟨T,g,h⟩
  rintro (⟨T,g,h⟩|h)
  · exact ⟨T,.inr g,h⟩
  exact (notMem_empty x h).elim

variable [LinearOrder I]

lemma region_ne (h : Stage F) (g : Switches b (edges I) Q) (S : Finset I) :
    (region b Q F S).Nonempty := (cap_ne b g (h.valid _ h.root)).mono (region_root h)

end AtgCheck.Scored
