import AtgCheck.ProbeSampler

/-! The greedy scan accepts a path only when all of its tiles are unused. Its output is disjoint and maximal in any scan order. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {l : ℕ}
namespace Greedy

def footprint (w : Chain X l) := univ.image w

def used (S : Finset (Chain X l)) := S.biUnion footprint

lemma mem_used {x : X} {S : Finset (Chain X l)} :
    x ∈ used S ↔ ∃ w ∈ S, ∃ i, w i = x := by simp [used,footprint]

lemma covers {w : Chain X l} {S : Finset (Chain X l)} (h : w ∈ S) (i : Fin l) :
    w i ∈ used S := mem_used.mpr ⟨w,h,i,rfl⟩

lemma mono {S T : Finset (Chain X l)} (h : S ⊆ T) : used S ⊆ used T := by
  intro x hx
  obtain ⟨w,hw,i,e⟩ := mem_used.mp hx
  exact mem_used.mpr ⟨w,h hw,i,e⟩

lemma budget (S : Finset (Chain X l)) : (used S).card ≤ S.card * l := by
  refine card_biUnion_le_card_mul _ _ _ fun w _ => ?_
  exact card_image_le.trans_eq (by simp)

def Separate (S : Finset (Chain X l)) :=
  ∀ w ∈ S, ∀ v ∈ S, ∀ i j, w i = v j → w = v

lemma Separate.insert {S : Finset (Chain X l)} (h : Separate S) {w : Chain X l}
    (fresh : ∀ i, w i ∉ used S) : Separate (insert w S) := by
  intro a h₁ b h₂ i j e
  rcases mem_insert.mp h₁ with rfl|ha <;> rcases mem_insert.mp h₂ with rfl|hb
  · rfl
  · exact (fresh i (e.symm ▸ covers hb j)).elim
  · exact (fresh j (e ▸ covers ha i)).elim
  · exact h _ ha _ hb _ _ e

variable (good : Chain X l → Prop)

def scan : List (Chain X l) → Finset (Chain X l)
  | [] => ∅
  | w :: t =>
    let S := scan t
    if good w ∧ ∀ i, w i ∉ used S then insert w S else S

structure Output (S : Finset (Chain X l)) (t : List (Chain X l)) : Prop where
  valid : ∀ w ∈ S, good w
  disjoint : Separate S
  maximal : ∀ w ∈ t, good w → ∃ i, w i ∈ used S

theorem output [NeZero l] (t : List (Chain X l)) : Output good (scan good t) t := by
  induction t with
  | nil => simp [scan,Output.mk,show Separate (∅ : Finset (Chain X l)) from by simp [Separate]]
  | cons w t ih =>
    rw [scan]
    split
    next h =>
      refine ⟨fun v m => ?_,ih.disjoint.insert h.2,?_⟩
      · rcases mem_insert.mp m with rfl|m
        · exact h.1
        · exact ih.valid _ m
      · intro v m ok
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨0,covers (mem_insert_self ..) _⟩
        obtain ⟨i,b⟩ := ih.maximal v m ok
        exact ⟨i,mono (subset_insert ..) b⟩
    next h =>
      refine ⟨ih.valid,ih.disjoint,?_⟩
      intro v m ok
      rcases List.mem_cons.mp m with rfl|m
      · by_contra! bad
        exact h ⟨ok,bad⟩
      exact ih.maximal v m ok

end Greedy

end AtgCheck.Probe
