import AtgCheck.MassTemplates
import AtgCheck.MassLoss
import Mathlib.Tactic.FinCases

/-! The same integral grid and rational selector radius work at all
prices on the six-party layout, with the two post-compression errors. -/
noncomputable section
namespace AtgCheck.Motif
open AtgCheck.Widths
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Schanuel TensorPrice
open scoped Classical

abbrev Site := Fin 6

def e (u v : Site) : Bool → Site := fun j => if j then v else u
def request : Fin 2 → Bool → Site := ![e 0 1,e 2 3]
def offer : Fin 8 → Bool → Site := ![e 0 2,e 0 4,e 2 4,e 3 5,e 1 2,e 1 5,e 2 5,e 3 4]
def p : Fin 2 → ℝ := ![1/3,1]
def q : Fin 8 → ℝ := ![8/31,4/31,40/93,16/31,8/31,4/31,40/93,16/31]

lemma metric : MetricBound p q request offer (31/16) := by
  intro r
  have h := Six.price (algebraMap ℚ ℂ) r 0 1 2 3 4 5
  simp [D,Fin.sum_univ_succ,Stamp.distOn,request,offer,e,p,q]
  linarith only [h]

theorem six {b : ℝ} (hb : 31/16 < b) :
    ∃ (d : ℕ) (r s : ℚ), 0 < d ∧ 0 < r ∧ r < s ∧ (s:ℝ)^2 < b ∧
    (net q d r).Finite ∧ ∀ x : Fin 2 → ℝ, (∀ i, 0≤x i) →
       Implements request (up d (normalized p x)) offer (net q d r) := by
  apply template (by intro i;fin_cases i <;> norm_num [p])
    (by intro i;fin_cases i <;> norm_num [q]) (by norm_num) hb request offer metric

end AtgCheck.Motif
