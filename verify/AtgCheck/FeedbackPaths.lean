import AtgCheck.FeedbackPlacement

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Concentrator
open Equiv

/-! Recover a concrete one-to-one output map from the recursive
certificate. Endpoints are fixed by the two banks of compaction
switches and the matching chosen in the smaller graph. -/

variable {n m b : ℕ}

def divide {s t : Vertices n} (h : t ⊆ s) : s ≃ t ⊕ (s \ t : Vertices n) := by
  have e : (s : Set (Fin n)) = (t : Set (Fin n)) ∪ ((s \ t : Vertices n) : Set (Fin n)) := by
    ext i
    simp only [mem_coe, Set.mem_union]
    constructor
    · intro hs
      by_cases ht : i ∈ t
      · exact .inl ht
      exact .inr (mem_sdiff.mpr ⟨hs,ht⟩)
    exact fun a => a.elim (@h i) (fun h' => (mem_sdiff.mp h').1)
  have d : Disjoint (t : Set (Fin n)) ((s \ t : Vertices n) : Set (Fin n)) :=
    Set.disjoint_left.mpr fun _ ht hi => (mem_sdiff.mp hi).2 ht
  exact (Equiv.setCongr e).trans (Equiv.Set.union d)

theorem Links.realize {A : Fin n → Fin m → Prop} {s : Vertices n} {t : Vertices m}
    (h : Links A s t) : ∃ p : s ≃ t, ∀ i : s, A i (p i) := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨hf.equiv f,fun i => e i i.2⟩

def Paths (net : ∀ b, Stage b) : (b : ℕ) → (s t : Selection b) → (s ≃ t) → Prop
  | 0,_,_,_ => True
  | b+1,s,t,p =>
      ∃ (u : Selection (b+1)) (hu : u ⊆ s) (v : Selection (b+1)) (hv : v ⊆ t)
        (match₀ : u ≃ v) (a z : Selection b)
        (left : (s \ u : Selection (b+1)) ≃ a)
        (right : (t \ v : Selection (b+1)) ≃ z) (q : a ≃ z),
        (∀ i : u, edge (net b).direct i (match₀ i)) ∧
        (∀ i : (s \ u : Selection (b+1)), (net b).compact i (left i)) ∧
        (∀ i : (t \ v : Selection (b+1)), (net b).compact i (right i)) ∧
        Paths net b a z q ∧
        p = (divide hu).trans ((match₀.sumCongr ((left.trans q).trans right.symm)).trans
          (divide hv).symm)

theorem realize {net : ∀ b, Stage b} {s t : Selection b} (h : Connect net b s t) :
    ∃ p : s ≃ t, Paths net b s t p := by
  induction b with
  | zero => exact ⟨Finset.equivOfCardEq h,trivial⟩
  | succ b ih =>
    obtain ⟨u,hu,v,hv,match₀,a,z,l,r,sub⟩ := h
    obtain ⟨f,hf⟩ := match₀.realize
    obtain ⟨left,hl⟩ := l.realize
    obtain ⟨right,hr⟩ := r.realize
    obtain ⟨q,hq⟩ := ih sub
    exact ⟨_,u,hu,v,hv,f,a,z,left,right,q,hf,hl,hr,hq,rfl⟩

end Concentrator
end AtgCheck.Feedback
