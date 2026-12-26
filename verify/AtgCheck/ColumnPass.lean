import OAI.NumberTheory.HeckeWeil.Flats.Sort
import Mathlib.Data.Fintype.Sort

/-! One simultaneous pass. Each fiber is reordered in increasing wire
order. The grouping is fixed before the data are read. -/
noncomputable section
namespace AtgCheck.Column
open scoped Classical
open Finset

variable {R : Type} [LinearOrder R] {n r s : ℕ}

structure Pass (group : Fin n → ℕ) (x y : Fin n → R) : Prop where
  perm : ∃ e : Equiv.Perm (Fin n), (∀ i, group (e i) = group i) ∧ ∀ i, y i = x (e i)
  sorted : ∀ i j, i ≤ j → group i = group j → y i ≤ y j

lemma can_sort (α : Type) [LinearOrder α] [Fintype α] (x : α → R) :
    ∃ e : Equiv.Perm α, Monotone (x ∘ e) := by
  let f := monoEquivOfFin α rfl
  let g := Tuple.sort (x ∘ f)
  refine ⟨(f.symm.toEquiv.trans g).trans f.toEquiv,?_⟩
  intro i j h
  exact Tuple.monotone_sort (x ∘ f) (f.symm.monotone h)

theorem pass (group : Fin n → ℕ) (x : Fin n → R) :
    ∃ y, Pass group x y := by
  choose p hp using fun a => can_sort {i // group i = a} (fun i => x i.val)
  let a := Equiv.sigmaFiberEquiv group
  let e := (a.symm.trans (Equiv.sigmaCongrRight p)).trans a
  have on_group (i : Fin n) (k : ℕ) (h : group i = k) : e i = (p k ⟨i,h⟩).val := by
    subst k
    rfl
  refine ⟨x ∘ e,⟨e,fun i => (p (group i) ⟨i,rfl⟩).property,fun _ => rfl⟩,?_⟩
  intro i j le h
  simp only [Function.comp_apply]
  rw [on_group i _ h,on_group j _ rfl]
  exact hp _ (show (⟨i,h⟩ : {v // group v = group j}) ≤ ⟨j,rfl⟩ from le)

variable {g : Fin n → ℕ} {x y : Fin n → R}

/-- A bijection maps some member of a nonempty subset back into
that subset whenever the image is contained in it. -/
lemma touches (e : Equiv.Perm (Fin n)) (t : Finset (Fin n)) {v : Fin n}
    (hv : v ∈ t) (h : ∀ i ∈ t, e i ∈ t) : ∃ i ∈ t, e i = v := by
  have sub : t.image e ⊆ t := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact h j hj
  have eq := eq_of_subset_of_card_le sub (card_image_of_injective _ e.injective).ge
  exact mem_image.mp (eq.symm ▸ hv : v ∈ t.image e)

lemma Pass.left (p : Pass g x y) (i : Fin n) :
    ∃ j, j ≤ i ∧ y i ≤ x j := by
  obtain ⟨e,group,row⟩ := p.perm
  by_contra! h
  let t := univ.filter (fun j => g j = g i ∧ i ≤ j)
  have stay (j) (hj : j ∈ t) : e j ∈ t := by
    obtain ⟨gij,le⟩ := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _, (group _).trans gij, le_of_not_ge ?_⟩
    intro l
    exact (h _ l).not_ge ((p.sorted _ _ le gij.symm).trans_eq (row j))
  obtain ⟨j,hj,hij⟩ := touches e t (v:=i) (by simp [t]) stay
  obtain ⟨gij,le⟩ := (mem_filter.mp hj).2
  exact (h i le_rfl).not_ge ((p.sorted _ _ le gij.symm).trans_eq ((row j).trans (congrArg x hij)))

lemma Pass.right (p : Pass g x y) (i : Fin n) :
    ∃ j, i ≤ j ∧ x j ≤ y i := by
  obtain ⟨e,group,row⟩ := p.perm
  by_contra! h
  let t := univ.filter (fun j => g j = g i ∧ j ≤ i)
  have stay (j) (hj : j ∈ t) : e j ∈ t := by
    obtain ⟨gij,le⟩ := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _, (group _).trans gij, le_of_not_ge ?_⟩
    intro l
    exact (h _ l).not_ge ((row j).symm.trans_le (p.sorted _ _ le gij))
  obtain ⟨j,hj,hij⟩ := touches e t (v:=i) (by simp [t]) stay
  obtain ⟨gij,le⟩ := (mem_filter.mp hj).2
  exact (h i le_rfl).not_ge (((row j).trans (congrArg x hij)).symm.trans_le (p.sorted _ _ le gij))

lemma Pass.finish (p : Pass g x y) (mono : Monotone g)
    (bad : ∀ i j, i ≤ j → x j < x i → g i = g j) : Monotone y := by
  intro i j h
  by_cases e : g i = g j
  · exact p.sorted i j h e
  obtain ⟨σ,group,row⟩ := p.perm
  have l : g (σ i) < g (σ j) := by rw [group,group]; exact lt_of_le_of_ne (mono h) e
  rw [row,row]
  exact le_of_not_gt fun r => l.ne (bad _ _ (mono.reflect_lt l).le r)

end AtgCheck.Column
