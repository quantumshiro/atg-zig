import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One-variable Lagrange weights, with the separation loss for every
coefficient. The same weights recover a functional on a Laurent family. -/
noncomputable section
namespace AtgCheck.Transfer.Interpolation
open Finset Polynomial
open scoped Classical
variable {n D : ℕ} {R δ : ℝ}

abbrev Nodes (D : ℕ) := Fin (D+1)

def weight (x : Nodes D → ℂ) (k i : Nodes D) :=
  (Lagrange.basis univ x i).coeff k.val

theorem delta {x : Nodes D → ℂ} (inj : Function.Injective x) (k j : Nodes D) :
    ∑ i, weight x k i * x i ^ j.val = if k = j then 1 else 0 := by
  have deg : (X^j.val : Polynomial ℂ).degree < #(univ : Finset (Nodes D)) := by
    rw [degree_X_pow,card_univ,Fintype.card_fin]
    exact_mod_cast j.isLt
  have eq := congrArg (fun p : Polynomial ℂ => p.coeff k.val) (Lagrange.eq_interpolate inj.injOn deg)
  simp only [Lagrange.interpolate_apply,coeff_X_pow,finsetSum_coeff,coeff_C_mul,eval_pow,eval_X] at eq
  simpa only [weight,mul_comm,Fin.val_inj,eq_comm] using eq.symm

theorem linear_factor {p : Polynomial ℂ} {B : ℝ} (hB : ∀ k, ‖p.coeff k‖ ≤ B)
    {x y : ℂ} (hy : ‖y‖ ≤ R) (hδ : 0 < δ) (sep : δ ≤ ‖x-y‖) (k : ℕ) :
    ‖(p * Lagrange.basisDivisor x y).coeff k‖ ≤ B*((1+R)/δ) := by
  have B0 := (norm_nonneg _).trans (hB 0)
  have R0 := (norm_nonneg _).trans hy
  have h : ‖(p*(X-C y)).coeff k‖ ≤ B*(1+R) := by
    cases k with
    | zero =>
      simp only [mul_coeff_zero,coeff_sub,coeff_X_zero,coeff_C_zero,zero_sub,
        norm_mul,norm_neg]
      exact (mul_le_mul (hB 0) hy (norm_nonneg _) B0).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) B0)
    | succ j =>
      rw [coeff_mul_X_sub_C,mul_add,mul_one]
      refine (norm_sub_le ..).trans (add_le_add (hB _) ?_)
      rw [norm_mul]
      exact mul_le_mul (hB _) hy (norm_nonneg _) B0
  rw [Lagrange.basisDivisor,mul_left_comm,coeff_C_mul,norm_mul,norm_inv,
    inv_mul_eq_div,← mul_div_assoc]
  exact div_le_div₀ (by positivity) h hδ sep

theorem weight_le (x : Nodes D → ℂ) (bound : ∀ i, ‖x i‖ ≤ R)
    (hδ : 0 < δ) (sep : ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖) (k i : Nodes D) :
    ‖weight x k i‖ ≤ ((1+R)/δ)^D := by
  have prod (s : Finset (Nodes D)) (hi : i ∉ s) :
      ∀ j, ‖(∏ t ∈ s, Lagrange.basisDivisor (x i) (x t)).coeff j‖ ≤
        ((1+R)/δ)^s.card := by
    induction s using Finset.induction_on with
    | empty => intro j; simp [coeff_one];split <;> simp
    | insert a s ha ih =>
      simp only [mem_insert,not_or] at hi
      intro j
      rw [prod_insert ha,card_insert_of_notMem ha,pow_succ,mul_comm]
      exact linear_factor (ih hi.2) (bound a) hδ (sep i a hi.1) j
  simpa only [weight,Lagrange.basis,card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin,Nodes,Nat.add_sub_cancel] using prod (univ.erase i) (notMem_erase i _) k.val
end AtgCheck.Transfer.Interpolation
