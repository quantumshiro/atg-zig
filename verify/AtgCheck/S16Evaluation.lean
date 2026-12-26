import AtgCheck.S16ChartCost

/-! Evaluating the unpowered family on a bounded complex chart. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

open Tensor TensorRate.Copy
variable [NumberField K] [Fintype I] {R H : ℝ}

def volume (m : ℕ) := Real.logb 2 (m+1)

lemma volume_nonneg (m : ℕ) : 0 ≤ volume m :=
  Real.logb_nonneg (by norm_num) (by simp)

lemma count (m D : ℕ) :
    (Fintype.card (Pattern m D):ℝ) = (2:ℝ)^(volume m*D) := by
  rw [Real.rpow_mul_natCast (by norm_num),volume,
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  simp [Pattern,Letter]

theorem evaluation (f : Family I K m D) (σ : K →+* ℂ) (x : Fin m → ℂ)
    (size : Height.size f ≤ H) (hr : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ (2:ℝ)^R) :
    fro (evaluate σ x f) ≤ (2:ℝ)^(bits I + H + D*(R+volume m)) := by
  have he (j : Letter m) : ‖letter x j‖ ≤ (2:ℝ)^R := by
    cases j with
    | none => simpa [letter] using Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hr
    | some j => exact hx j
  have e (i : I) (w : Pattern m D) :
      ‖σ (f (i,w))*monomial x w‖ ≤ (2:ℝ)^H * ((2:ℝ)^R)^D := by
    rw [norm_mul,monomial,norm_prod]
    exact mul_le_mul (Height.arch size σ _) ((prod_le_prod (fun _ _ => norm_nonneg _)
      (fun j _ => he (w j))).trans_eq (by simp)) (by positivity) (by positivity)
  rw [add_assoc]
  apply Arch.coordinates
  intro i
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun w _ => e i w)).trans_eq
  rw [sum_const,nsmul_eq_mul,card_univ,count,←Real.rpow_mul_natCast (by norm_num),
    ←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num)]
  congr 1
  ring

end AtgCheck.Transfer.Chart
