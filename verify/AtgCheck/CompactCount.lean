import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A counting argument for sparse compaction advice. Use the finite
space of ordered neighbor lists, allowing repeated edges. -/
noncomputable section
namespace AtgCheck.Compact
open scoped Classical
open Finset
variable {n m d c M t a b : ℕ}

abbrev Table (n m d : ℕ) := Fin n → Fin d → Fin m

def nb (f : Table n m d) (s : Finset (Fin n)) : Finset (Fin m) :=
  s.biUnion (fun i => univ.image (f i))

def box (d : ℕ) (s : Finset (Fin n)) (u : Finset (Fin m)) : Finset (Table n m d) :=
  Fintype.piFinset fun i => if i ∈ s then Fintype.piFinset fun _ : Fin d => u else univ

lemma enclosed (f : Table n m d) (s : Finset (Fin n)) (u : Finset (Fin m))
    (h : nb f s ⊆ u) : f ∈ box d s u := by
  apply Fintype.mem_piFinset.mpr
  intro i
  split
  · rename_i hi
    exact Fintype.mem_piFinset.mpr fun j => h (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_univ j)⟩)
  exact mem_univ _

lemma size (s : Finset (Fin n)) (u : Finset (Fin m)) (d : ℕ) :
    (box d s u).card = u.card^(d*s.card) * m^(d*(n-s.card)) := by
  rw [box,Fintype.card_piFinset]
  simp only [apply_ite Finset.card,Fintype.card_piFinset,prod_const,card_univ,
    Fintype.card_fin,Fintype.card_fun]
  rw [prod_ite,prod_const,prod_const,filter_not,filter_mem_eq_inter,univ_inter,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,pow_mul,pow_mul]

def events (n m d a b : ℕ) : Finset (Table n m d) :=
  (univ.powersetCard a).biUnion fun s => (univ.powersetCard b).biUnion (box d s)

lemma avoid {f : Table n m d} (h : f ∉ events n m d a b)
    (l : b ≤ m) (s : Finset (Fin n)) (p : s.card = a) : b < (nb f s).card := by
  by_contra! bad
  obtain ⟨u,sub,_,card⟩ := exists_subsuperset_card_eq (subset_univ _) bad (by simpa using l)
  exact h (mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨subset_univ _,p⟩,
    mem_biUnion.mpr ⟨u,mem_powersetCard.mpr ⟨subset_univ _,card⟩,enclosed _ _ _ sub⟩⟩)

lemma count (n m d a b : ℕ) :
    (events n m d a b).card ≤ n.choose a * (m.choose b * (b^(d*a)*m^(d*(n-a)))) := by
  apply card_biUnion_le.trans
  apply le_trans (sum_le_card_nsmul _ _ (m.choose b * (b^(d*a)*m^(d*(n-a)))) ?_)
  · simp
  intro s hs
  apply card_biUnion_le.trans
  apply le_trans (sum_le_card_nsmul _ _ (b^(d*a)*m^(d*(n-a))) ?_)
  · simp
  intro u hu
  rw [size,(mem_powersetCard.mp hs).2,(mem_powersetCard.mp hu).2]

def budget (n m d a b : ℕ) : ℝ :=
  (n.choose a:ℝ) * m.choose b * ((b:ℝ)/m)^(d*a)

lemma estimate (hm : 0 < m) (n d a b : ℕ) :
    ((events n m d a b).card:ℝ) ≤ budget n m d a b * Fintype.card (Table n m d) := by
  have l : 0 < (m:ℝ) := by positivity
  apply (Nat.cast_le (α:=ℝ) |>.mpr (count n m d a b)).trans
  simp only [Table,Fintype.card_fun,Fintype.card_fin,budget]
  push_cast
  by_cases le : a ≤ n
  · rw [← pow_mul,show d*n = d*a + d*(n-a) by rw [← mul_add,Nat.add_sub_of_le le],pow_add,div_pow]
    field_simp
    exact le_rfl
  simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge le)]

end AtgCheck.Compact
