import AtgCheck.IslandRamCells

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Signed descriptor sum and unscaled support count. Neither
dyadic coefficients nor cancellation change the number of traces. -/
namespace Cells.Assignment
variable {I : Type} [Fintype I] {d r k : ℕ} {p : I → Islands.Descriptor d r}
  (a : Assignment p k)

abbrev Row := Fin r → a.Guess
abbrev Path := I × a.Row

def trace (i : I) (g : a.Row) := (p i).sign * ∏ j, a.score (i,j) (g j)
def term (i : I) := (2:ℚ)^(p i).exponent * (↑(∑ g, a.trace i g):ℚ)
def signed := ∑ i, a.term i
def support := univ.filter (fun g : a.Path => a.trace g.1 g.2 ≠ 0)
def count := ∑ i, ∑ g, |a.trace i g|

theorem magnitude (i : I) (g : a.Row) :
    |a.trace i g| = ∏ j, |a.score (i,j) (g j)| := by
  rw [trace,abs_mul,abs_prod]
  simp [Islands.Descriptor.sign,apply_ite abs]

theorem bound (i : I) (g : a.Row) : |a.trace i g| ≤ 1 := by
  rw [magnitude]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => a.unit _ _)

theorem population : a.count = (a.support.card:ℤ) := by
  rw [count,support,card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro g _
  by_cases h : a.trace i g=0
  · simp [h]
  simp only [ne_eq,h,not_false_eq_true,if_true]
  exact le_antisymm (a.bound i g) (by have := abs_pos.mpr h; omega)

theorem coefficient (i : I) : a.term i = (p i).value := by
  simp only [term,trace,←mul_sum]
  rw [←Fintype.prod_sum (fun j g => a.score (i,j) g)]
  have eq := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun j _ => (a.exact i j).1)
  rw [eq]
  rfl

theorem paths (i : I) : (∑ g, |a.trace i g|) = (p i).count := by
  simp only [magnitude]
  rw [←Fintype.prod_sum (fun j g => |a.score (i,j) g|)]
  exact prod_congr rfl fun j _ => (a.exact i j).2

theorem equivalent : a.signed = Islands.stage p ∧ a.count = Islands.population p :=
  ⟨sum_congr rfl fun i _ => a.coefficient i,sum_congr rfl fun i _ => a.paths i⟩

theorem panel : a.signed = Tasks.Panel.result (Islands.panel p) ∧
    (a.support.card:ℤ) = Tasks.Panel.number (Islands.panel p) :=
  ⟨a.equivalent.1.trans (Islands.exact_sum p),
    a.population.symm.trans (a.equivalent.2.trans (Islands.exact_paths p))⟩

end Cells.Assignment
end AtgCheck.IslandRam
