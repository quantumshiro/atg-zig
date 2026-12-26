import AtgCheck.HalfCycle

/-! A separate finite criterion. The observed initial energy and
correction squares can save many lane bits on small instances. -/
noncomputable section
namespace AtgCheck.Halving
open Finset Dose
open scoped BigOperators Classical
variable {A B C D R n x m k N X F z y : ℝ} {r : ℕ}

/-- Exact accumulated bound for squared energy. -/
theorem observed (r : ℕ) (E V : ℕ → ℝ) (hk : 0≤k) (hv : ∀ i<r, 0≤V i)
    (step : ∀ i<r, E (i+1) ≤ 1/4*E i + A^2*((k*m)^2+k*V i)) :
    E r ≤ E 0/4^r + A^2*(r*(k*m)^2+k*∑ i ∈ range r, V i) := by
  have h := losses (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    E (fun i => A^2*((k*m)^2+k*V i)) r
    (fun i g => by have := hv i g; positivity) step
  simp only [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    one_mul,inv_pow,div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- The certificate is evaluated without intermediate square roots.
Here X is the numerator, d is the reference denominator and A/b is
the maximum error coefficient for a block. -/
theorem measured (r : ℕ) (E V : ℕ → ℝ) {d b total : ℝ} (hd : 0<d) (hb : 0<b)
    (hk : 0≤k) (hv : ∀ i<r, 0≤V i)
    (step : ∀ i<r, 4*b^2*E (i+1) ≤ b^2*E i + 4*A^2*((k*m)^2+k*V i))
    (cost : total ≤ N*m+2*Real.sqrt (E r)) (base : 2*d*N*m≤X)
    (test : 16*d^2*b^2*E 0 ≤ 4^r*(b^2*(X-2*d*N*m)^2 -
      16*d^2*A^2*(r*(k*m)^2+k*∑ i ∈ range r, V i))) :
    total ≤ X/d/2 := by
  have loss (i) (hi : i < r) : E (i+1) ≤ 1/4*E i + (A/b)^2*((k*m)^2+k*V i) := by
    apply le_of_mul_le_mul_left _ (show 0<4*b^2 by positivity)
    field_simp
    linarith only [step i hi]
  have est := observed r E V hk hv loss
  have upper : 4*d*Real.sqrt (E r) ≤ X-2*d*N*m := by
    rw [← Real.sqrt_sq (show 0≤4*d by positivity),← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨sub_nonneg.mpr base,?_⟩
    apply (mul_le_mul_of_nonneg_left est (sq_nonneg (4*d))).trans
    field_simp
    linarith only [test]
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ hd]
  linarith only [upper,mul_le_mul_of_nonneg_left cost hd.le]

end AtgCheck.Halving
