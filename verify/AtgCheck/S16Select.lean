import AtgCheck.S16Signs

/-! The budget on every retained product, including its sign and
the multiplier for its embedding. -/
noncomputable section
namespace AtgCheck.Transfer.Power
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open scoped Classical
open Finset
variable {I K : Type} {t k : ℕ} {A e : ℝ}

variable {P : Bound I} {d h : ℕ} {M w g : ℝ}

theorem value (x y v : Factor P d h M) (j : Word t k) (i : Fin t) :
    (letter x y v j i).value = letter x.value y.value v.value j i := by
  simp only [letter,choose,minus,plus,apply_ite Factor.value]

theorem price {x y v : Factor P d h M} (hx : x.price ≤ w+1)
    (hy : y.price ≤ w+1) (hv : v.price ≤ w-g)
    (hg : 0 ≤ g) (slack : 2*k*(1+g) ≤ t*g/2) (j : Word t k) :
    ∑ i, (letter x y v j i).price ≤ t*(w-g/2) := by
  let m := j.1.1.val ∪ j.1.2.val
  have broad : v.price ≤ w+1 := by linarith
  have cheap (i) (hi : i ∉ m) : letter x y v j i = v := by
    have ni : i ∉ j.2.val := fun e => hi (mem_powerset.mp j.2.property e)
    unfold m at hi
    rw [mem_union,not_or] at hi
    simp [letter,choose,plus,ni,hi]
  have cost (i) : (letter x y v j i).price ≤ (w-g) + if i ∈ m then (1+g) else 0 := by
    split
    · rw [show w-g+(1+g) = w+1 by ring]
      unfold letter choose minus plus
      split_ifs <;> assumption
    · rename_i hi
      rw [cheap i hi,add_zero]
      exact hv
  apply (sum_le_sum fun i _ => cost i).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite,
    filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,sum_const_zero,add_zero]
  have size : (m.card : ℝ) ≤ 2*k := by exact_mod_cast exceptions j.1.1 j.1.2
  have bound := (mul_le_mul_of_nonneg_right size (by linarith : 0 ≤ 1+g)).trans slack
  linarith

variable {J : Type} [Fintype J]

def menu (t k : ℕ) (x y v : J → Factor P d h M) (c : J → ℂ) (hc : ∀ j, ‖c j‖ ≤ M)
    (hx : ∀ j, (x j).price ≤ w+1) (hy : ∀ j, (y j).price ≤ w+1)
    (hv : ∀ j, (v j).price ≤ w-g) (hg : 0 ≤ g) (slack : 2*k*(1+g) ≤ t*g/2) :
    Products (J × Word t k) P t d h M (t*(w-g/2)) where
  factors j := letter (x j.1) (y j.1) (v j.1) j.2
  scalar j := c j.1 * sign j.2
  bound j := by simpa [sign,norm_mul] using hc j.1
  budget j := price (hx _) (hy _) (hv _) hg slack j.2

theorem menu_value (t k : ℕ) (x y v : J → Factor P d h M) (c : J → ℂ) (hc : ∀ j, ‖c j‖ ≤ M)
    (hx : ∀ j, (x j).price ≤ w+1) (hy : ∀ j, (y j).price ≤ w+1)
    (hv : ∀ j, (v j).price ≤ w-g) (hg : 0 ≤ g) (slack : 2*k*(1+g) ≤ t*g/2) :
    (menu t k x y v c hc hx hy hv hg slack).value =
      ∑ j, c j • selected t k (x j).value (y j).value (v j).value := by
  funext i
  simp only [Products.value,menu,Finset.sum_apply,Fintype.sum_prod_type,
    signed,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,tensor,value,mul_assoc]

end AtgCheck.Transfer.Power
