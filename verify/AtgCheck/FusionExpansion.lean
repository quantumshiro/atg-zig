import AtgCheck.FusionCell

/-! Open all old fields at both ends, install the six-site identities,
and place the common exponents outside the contraction. -/
noncomputable section
namespace AtgCheck.Fusion
open Finset
open scoped Classical

variable {I : Type} [Fintype I] (c : I → Cell)

abbrev End := ∀ i, (c i).End
abbrev Choice := ∀ i, (c i).Menu
abbrev Data (h : Choice c) := ∀ i, (c i).Wire (h i)
abbrev Arguments (h : Choice c) := (End c × End c) × Data c h

def shift (h : Choice c) := ∑ i, (c i).scalar (h i)

variable (old : End c → End c → ℤ)

def value (h : Choice c) (y : Arguments c h) :=
  old y.1.1 y.1.2 * ∏ i, ∏ s, (c i).entry (y.1.1 i) (y.1.2 i) (h i) (y.2 i) s

lemma diagonal :
    (∑ a : End c, (old a a:ℚ)) =
    ∑ p : End c × End c, (old p.1 p.2:ℚ) * ∏ i, if p.1 i = p.2 i then (1:ℚ) else 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [Fintype.prod_ite_zero,prod_const_one,← funext_iff]
  simp

lemma factors (h : Choice c) :
    (∑ p : End c × End c, (old p.1 p.2:ℚ) * ∏ i, ((c i).coefficient (p.1 i) (p.2 i) (h i):ℚ)) =
      ∑ y : Arguments c h, (value c old h y:ℚ) := by
  simp only [Cell.coefficient,Int.cast_sum,Int.cast_prod,Fintype.prod_sum,mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [value,Int.cast_mul,Int.cast_prod]

theorem replacement :
    (∑ a, old a a : ℤ) = ∑ h, (2:ℚ)^shift c h * (∑ y, value c old h y : ℤ) := by
  have e := Planes.expand (I:=I) (K:=fun i => (c i).Menu)
    (fun p : End c × End c => (old p.1 p.2:ℚ))
    (fun i p => if p.1 i = p.2 i then (1:ℚ) else 0)
    (fun i h => (2:ℚ)^(c i).scalar h)
    (fun i h p => ((c i).coefficient (p.1 i) (p.2 i) h:ℚ))
    (fun i p => (c i).expand (p.1 i) (p.2 i))
  rw [Int.cast_sum,diagonal,e]
  refine sum_congr rfl fun h _ => ?_
  rw [factors,Int.cast_sum]
  congr 1
  unfold shift
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,zpow_add₀ (by norm_num : (2:ℚ)≠0),ih]

end AtgCheck.Fusion
