import AtgCheck.HistogramFields
import AtgCheck.MassSix

/-! The eight local selector agreements force a single ordered
expansion. The outer histogram and exponent have no extra witnesses. -/
namespace AtgCheck.Histogram
open AtgCheck.Motif Finset
open scoped Classical
variable {K A : Type} {r : ℕ}

abbrev Sequence (K : Type) (n : ℕ) := Fin n → K

theorem six_agree {P : Type} (x : Site → P)
    (h : ∀ i, x (offer i false) = x (offer i true)) :
    ∀ j, x j = x 0 := by
  have a : x 0 = x 2 := h 0
  have b : x 0 = x 4 := h 1
  have d : x 1 = x 2 := h 4
  have f : x 2 = x 5 := h 6
  have z : x 3 = x 5 := h 3
  intro j
  fin_cases j
  · rfl
  · exact d.trans a.symm
  · exact a.symm
  · exact z.trans (f.symm.trans a.symm)
  · exact b.symm
  · exact f.symm.trans a.symm

variable [DecidableEq K] (c : Code K) (m : K → ℕ)

def agrees (x : Site → Sequence K r) :=
  (∀ i, c.pack (List.ofFn (x (offer i false))) =
    c.pack (List.ofFn (x (offer i true)))) ∧
  ∀ j, counts (x j) = m

theorem common (x : Site → Sequence K r) :
    agrees c m x ↔ ∃! y, x = (fun _ => y) ∧ counts y = m := by
  constructor
  · intro h
    have same := six_agree x (fun i => List.ofFn_injective (c.injective (h.1 i)))
    exact ⟨x 0,⟨funext same,h.2 0⟩,fun y hy => (congrFun hy.1 0).symm⟩
  · rintro ⟨y,⟨rfl,h⟩,_⟩
    exact ⟨fun _ => rfl,fun _ => h⟩

variable [Fintype K] [AddCommMonoid A]

theorem once (f : (Site → Sequence K r) → A) :
    (∑ x, if agrees c m x then f x else 0) =
      ∑ y : Sequence K r with counts y = m, f (fun _ => y) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun y _ => fun _ => y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,fun _ => rfl,fun _ => (mem_filter.mp hy).2⟩
  · intro a _ b _ eq
    exact congrFun eq 0
  intro x hx
  obtain ⟨y,⟨eq,ok⟩,_⟩ := (common c m x).mp (mem_filter.mp hx).2
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,ok⟩,eq.symm⟩

theorem compressed (a b : K → ℕ) (u v : ℕ) (f : (Site → Sequence K r) → A) :
    (∑ p ∈ profiles (Fin r) K, if sum a p ≤ u ∧ sum b p ≤ v then
      ∑ x, if agrees c p x then f x else 0 else 0) =
      ∑ y, if (∑ i, a (y i)) ≤ u ∧ (∑ i, b (y i)) ≤ v then f (fun _ => y) else 0 := by
  simp_rw [once]
  exact retained (I:=Fin r) a b u v (fun y => f (fun _ => y))

end AtgCheck.Histogram
