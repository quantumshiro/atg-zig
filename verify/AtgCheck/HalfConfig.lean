import AtgCheck.CorrectionSquare

/-! Explicit sufficient conditions for a round. The constant A
includes the loss from iterating the block recurrence. -/
noncomputable section
namespace AtgCheck.Halving
open Finset Dose
open scoped BigOperators Classical
variable {A B C D R n x m k N X F z y : ℝ} {r : ℕ}

structure Parameters (r : ℕ) (A B C D R : ℝ) : Prop where
  aggregate : 1≤A
  structural : 1≤C
  coefficients : 2*A*C^2≤B
  tail : A^2*C^2≤B
  energy : 8*(1/2:ℝ)^r*C ≤ 1
  means : 2*A*C≤D
  slack : 8*(1+2*A)*C ≤ R
  large : 512*A^2*B*D^2 ≤ R

namespace Parameters
variable (p : Parameters r A B C D R)
include p

theorem positive : 0<A ∧ 0<C ∧ 0<B ∧ 1≤D ∧ C≤R ∧ 0<R ∧ D^2≤R := by
  have ha := p.aggregate
  have hc := p.structural
  have hu : 1≤A*C := one_le_mul_of_one_le_of_one_le ha hc
  have hb : 1≤B := by nlinarith [sq_nonneg (A*C-1),p.tail]
  have hd : 1≤D := by linarith [p.means]
  have hr : C≤R := by linarith [p.slack]
  have a : 1≤A^2*B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) hb
  refine ⟨by linarith,by linarith,by linarith,hd,hr,by linarith,?_⟩
  linarith [mul_le_mul_of_nonneg_right a (sq_nonneg D),sq_nonneg D,p.large]

theorem size (hn : 0≤n) (s : k*R ≤ C*n) : k ≤ n := by
  obtain ⟨_,_,_,_,cr,hr,_⟩ := p.positive
  apply le_of_mul_le_mul_right _ hr
  exact s.trans ((mul_le_mul_of_nonneg_right cr hn).trans_eq (mul_comm ..))

theorem corrections (hX : 0≤X) (h : 512*A^2*B*F ≤ X)
    (loss : z ≤ B*(X*F+D^2*X^2/R)) :
    2*A*Real.sqrt z ≤ X/8 := by
  obtain ⟨ha,_,hb,_,_,hr,_⟩ := p.positive
  have u : 512*A^2*B*(D^2*X^2/R) ≤ X^2 := by
    rw [← mul_div_assoc,div_le_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_right p.large (sq_nonneg X)]
  by_cases hn : z≤0
  · rw [Real.sqrt_eq_zero_of_nonpos hn,mul_zero]
    positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (le_of_not_ge hn)]
  linarith only [mul_le_mul_of_nonneg_right h hX,u,
    mul_le_mul_of_nonneg_left loss (sq_nonneg A)]

theorem base_load (hm : 0≤m) (h : n*m≤X) (hX : 0≤X) (s : k*R≤C*n) :
    (1+2*A)*(k*m) ≤ X/8 := by
  obtain ⟨ha,hc,_,_,_,hr,_⟩ := p.positive
  have q : k*m*R≤C*X := by
    linarith only [mul_le_mul_of_nonneg_right s hm,mul_le_mul_of_nonneg_left h hc.le]
  apply le_of_mul_le_mul_right _ hr
  linarith only [mul_le_mul_of_nonneg_right p.slack hX,
    mul_le_mul_of_nonneg_left q (show 0≤1+2*A by positivity)]

end Parameters
end AtgCheck.Halving
