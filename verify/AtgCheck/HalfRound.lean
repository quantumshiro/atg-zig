import AtgCheck.HalfConfig

/-! One step of the load induction. k is the number of positions just
after the regrouping and N is the number remaining after r blocks. -/
noncomputable section
namespace AtgCheck.Halving
open Finset Dose
open scoped BigOperators Classical
variable {A B C D R n x m k N X F z y : ℝ} {r : ℕ}

namespace Parameters
variable (p : Parameters r A B C D R)
include p

theorem half (hX : 0≤X) (hm : 0≤m) (minLoad : n*m≤X) (s : k*R≤C*n)
    (stay : N≤k) (y0 : y ≤ C*X)
    (hf : 512*A^2*B*F ≤ X)
    (err : z ≤ B*(X*F+D^2*X^2/R))
    {finish total : ℝ}
    (decay : finish ≤ (1/2)^r*y+A*(k*m+Real.sqrt z))
    (cost : total ≤ N*m+2*finish) : total ≤ X/2 := by
  have base := p.base_load hm minLoad hX s
  have cap := p.corrections hX hf err
  have energy : (1/2:ℝ)^r*y ≤ X/8 := by
    linarith only [mul_le_mul_of_nonneg_right p.energy hX,
      mul_le_mul_of_nonneg_left y0 (show 0≤(1/2:ℝ)^r by positivity)]
  linarith only [energy,decay,base,cap,cost,mul_le_mul_of_nonneg_right stay hm]

theorem rescale (hX : 0≤X) (stay : N≤k) (hq : 0≤y)
    (controlled : k*y ≤ A*C*X) : N*y ≤ D*(X/2) := by
  linarith only [controlled,mul_le_mul_of_nonneg_right stay hq,
    mul_le_mul_of_nonneg_right p.means hX]

theorem run (hX : 0≤X) (hm : 0≤m) (hk : 0≤k) (minLoad : n*m≤X) (s : k*R≤C*n)
    (stay : N≤k) (hf : 512*A^2*B*F ≤ X) (u v : ℕ → ℝ) {a total : ℝ}
    (ha : 0≤a) (coeff : a*(r+1) ≤ A)
    (u0 : 0≤u 0) (input : u 0 ≤ C*X) (hv : ∀ i<r,0≤v i)
    (step : ∀ i<r, u (i+1)^2 ≤ 1/4*u i^2 + a^2*((k*m)^2 + k*v i))
    (err : k*∑ i ∈ range r, v i ≤ B*(X*F+D^2*X^2/R))
    (cost : total ≤ N*m+2*u r) : total ≤ X/2 := by
  refine p.half hX hm minLoad s stay input hf err ?_ cost
  exact (Dose.decay r u v ha hm hk u0 hv step).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right coeff (by positivity)))

end Parameters
end AtgCheck.Halving
