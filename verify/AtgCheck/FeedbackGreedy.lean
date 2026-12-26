import AtgCheck.FeedbackMatchingAdvice

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Concentrator
open Equiv

/-! A maximal direct matching leaves fewer than ceil(n/8) on each
side. The two small residual sets are handled by compaction. -/

variable {n m : ℕ}

def Links (A : Fin n → Fin m → Prop) (s : Vertices n) (t : Vertices m) :=
  ∃ f, Set.BijOn f (s : Set (Fin n)) (t : Set (Fin m)) ∧ ∀ i ∈ s, A i (f i)

lemma Links.card {A : Fin n → Fin m → Prop} {s : Vertices n} {t : Vertices m}
    (h : Links A s t) : s.card = t.card := by
  obtain ⟨f,hf,_⟩ := h
  simpa using Fintype.card_congr (hf.equiv f)

lemma Links.insert {A : Fin n → Fin m → Prop} {s : Vertices n} {t : Vertices m}
    {i : Fin n} {j : Fin m} (h : Links A s t) (hi : i ∉ s) (hj : j ∉ t) (e : A i j) :
    Links A (insert i s) (insert j t) := by
  obtain ⟨f,hf,w⟩ := h
  let g := Function.update f i j
  have eq (x) (hx : x ∈ s) : g x = f x :=
    Function.update_of_ne (ne_of_mem_of_not_mem hx hi) ..
  have gi : g i = j := Function.update_self ..
  have b := hf.congr (show Set.EqOn f g s from fun x hx => (eq x hx).symm)
  refine ⟨g,?_,?_⟩
  · rw [coe_insert,coe_insert,←gi]
    exact b.insert (by simpa only [gi,mem_coe] using hj)
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact gi ▸ e
  rw [eq x h]
  exact w x h

lemma greedy (A : Fin n → Fin n → Prop) (s t : Vertices n) :
    ∃ u ⊆ s, ∃ v ⊆ t, Links A u v ∧ ∀ i ∈ s \ u, ∀ j ∈ t \ v, ¬ A i j := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅,empty_subset _,∅,empty_subset _,⟨id,by simp,by simp⟩,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu,v,hv,h,k⟩ := ih
    by_cases f : ∃ j ∈ t \ v, A i j
    · obtain ⟨j,hj,e⟩ := f
      obtain ⟨tj,vj⟩ := mem_sdiff.mp hj
      refine ⟨insert i u, insert_subset_insert i hu,insert j v, insert_subset tj hv,
        h.insert (fun a => hi (hu a)) vj e,?_⟩
      intro x hx y hy
      obtain ⟨xs,xu⟩ := mem_sdiff.mp hx
      obtain ⟨yt,yv⟩ := mem_sdiff.mp hy
      exact k _ (mem_sdiff.mpr ⟨(mem_insert.mp xs).resolve_left
          (fun e => xu (mem_insert.mpr (.inl e))),fun e => xu (mem_insert_of_mem e)⟩) _
        (mem_sdiff.mpr ⟨yt,fun e => yv (mem_insert_of_mem e)⟩)
    refine ⟨u,hu.trans (subset_insert _ _),v,hv,h,?_⟩
    intro x hx y hy
    obtain ⟨hxi,hxu⟩ := mem_sdiff.mp hx
    rcases mem_insert.mp hxi with rfl|hxs
    · exact fun e => f ⟨y,hy,e⟩
    exact k _ (mem_sdiff.mpr ⟨hxs,hxu⟩) _ hy

theorem partial_match {g : Advice n} (h : Hits g) (s t : Vertices n) (eq : s.card = t.card) :
    ∃ u ⊆ s, ∃ v ⊆ t, Links (edge g) u v ∧ (s \ u).card = (t \ v).card ∧
      (s \ u).card < cutoff n := by
  obtain ⟨u,hu,v,hv,k,z⟩ := greedy (edge g) s t
  have size : (s \ u).card = (t \ v).card := by
    rw [card_sdiff_of_subset hu,card_sdiff_of_subset hv,eq,k.card]
  refine ⟨u,hu,v,hv,k,size,lt_of_not_ge fun e => ?_⟩
  obtain ⟨i,hi,j,hj,he⟩ := h _ _ e (e.trans_eq size)
  exact z _ hi _ hj he

lemma compact {A : Fin n → Fin m → Prop} {s : Vertices n} (h : Compact.Feasible A s) :
    ∃ t, Links A s t := by
  obtain ⟨f,inj,e⟩ := h
  exact ⟨s.image f,f,by rw [coe_image]; exact inj.bijOn_image,e⟩

end Concentrator
end AtgCheck.Feedback
