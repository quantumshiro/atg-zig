import AtgCheck.FeedbackBalance

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Balance

/-! Reassign intact rail intervals without moving the tasks. A
maximum-retention assignment cannot send and receive at the same
factor, since swapping two targets would retain one more interval. -/

namespace Relay
variable {I : Type} [Fintype I] {T p : ℕ}

abbrev Assignment (I : Type) (T p : ℕ) := I ≃ Fin T × Fin p

def retained (old : I → Fin T) (e : Assignment I T p) :=
  univ.filter (fun i => old i = (e i).1)

def set (f : I → Fin T) (a : Fin T) := univ.filter (f · = a)

def after (e : Assignment I T p) : I → Fin T := fun i => (e i).1

lemma exact (e : Assignment I T p) (a : Fin T) : (set (after e) a).card = p := by
  let f : Fin p → I := fun j => e.symm (a,j)
  have sub : set (after e) a = univ.image f := by
    ext i
    rw [set,mem_filter,mem_image]
    constructor
    · rintro ⟨_,h⟩
      exact ⟨(e i).2,mem_univ _,e.symm_apply_eq.mpr (Prod.ext h.symm rfl)⟩
    rintro ⟨j,_,rfl⟩
    simp [after,f]
  rw [sub,card_image_of_injective _ (show Function.Injective f from
    fun _ _ h => congrArg Prod.snd (e.symm.injective h)),card_univ,Fintype.card_fin]

lemma aligned {old : I → Fin T} {e : Assignment I T p}
    (h : ∀ f : Assignment I T p, (retained old f).card ≤ (retained old e).card)
    (a : Fin T) : set old a ⊆ set (after e) a ∨ set (after e) a ⊆ set old a := by
  by_contra! fail
  obtain ⟨i,hi,ni⟩ := not_subset.mp fail.1
  obtain ⟨j,hj,nj⟩ := not_subset.mp fail.2
  have oi := (mem_filter.mp hi).2
  have ej := (mem_filter.mp hj).2
  have move : i ∉ retained old e := fun k => ni (mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp k).2.symm.trans oi⟩)
  have give : j ∉ retained old e := fun k => nj (mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp k).2.trans ej⟩)
  let f := (Equiv.swap i j).trans e
  have sub : retained old e ⊆ retained old f := by
    intro x hx
    have q := Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx move)
      (ne_of_mem_of_not_mem hx give)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change old x = (e (Equiv.swap i j x)).1
    rw [q]
    exact (mem_filter.mp hx).2
  have add : i ∈ retained old f := by
    apply mem_filter.mpr
    rw [show f i = e j by simp [f]]
    exact ⟨mem_univ _,oi.trans ej.symm⟩
  exact (h f).not_gt (card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨i,add,move⟩))

def moved (old : I → Fin T) (e : Assignment I T p) (a : Fin T) :=
  (set old a \ set (after e) a).card + (set (after e) a \ set old a).card

omit [Fintype I] in
lemma distance (s t : Finset I) (h : s ⊆ t ∨ t ⊆ s) :
    (((s \ t).card + (t \ s).card:ℕ):ℝ) = |(s.card:ℝ)-t.card| := by
  rcases h with h|h
  · rw [sdiff_eq_empty_iff_subset.mpr h,card_empty,zero_add,card_sdiff_of_subset h,
      Nat.cast_sub (card_le_card h),abs_sub_comm,abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast card_le_card h)
  rw [sdiff_eq_empty_iff_subset.mpr h,card_empty,add_zero,card_sdiff_of_subset h,
    Nat.cast_sub (card_le_card h),abs_of_nonneg]
  exact sub_nonneg.mpr (by exact_mod_cast card_le_card h)

theorem assign (old : I → Fin T) (total : Fintype.card I = T*p) :
    ∃ e : Assignment I T p, ∀ a, (set (after e) a).card = p ∧
      (moved old e a:ℝ) = |((set old a).card:ℝ)-p| := by
  have ne : Nonempty (Assignment I T p) := ⟨Fintype.equivOfCardEq (by simpa using total)⟩
  obtain ⟨e,_,h⟩ := univ.exists_max_image (fun e : Assignment I T p =>
    (retained old e).card) univ_nonempty
  refine ⟨e,fun a => ⟨exact e a,?_⟩⟩
  rw [moved,distance _ _ (aligned (fun f => h f (mem_univ _)) a),exact]

end Relay
end Balance
end AtgCheck.Feedback
