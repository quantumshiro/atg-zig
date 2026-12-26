import AtgCheck.BarEstimates

/-! Convert a bound on total corrections and inherited excesses to
the quadratic error term in the block-energy recurrence. -/
noncomputable section
namespace AtgCheck.Halving
open Finset Dose
open scoped BigOperators Classical
variable {A B C D R n x m k N X F z y : ℝ} {r : ℕ}

lemma charge {a t : ℝ} (ha : 0≤a) : a^2≤2*t*a + excess a t^2 := by
  unfold excess
  rcases le_total t a with h|h
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg t]
  · rw [max_eq_right (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right h ha]

lemma sum_charge {I : Type} [Fintype I] (f : I → ℝ) (hf : ∀ i, 0≤f i) (t : ℝ) :
    (∑ i, (f i)^2) ≤ 2*t*∑ i, f i + ∑ i, excess (f i) t^2 := by
  have h := sum_le_sum (s:=univ) (fun i _ => charge (t:=t) (hf i))
  rw [sum_add_distrib,← mul_sum] at h
  exact h

lemma lost {I : Type} [Fintype I] (f : I → ℝ) (hf : ∀ i, 0≤f i)
    (ha : 0≤A) (hc : 0≤C) (hn : 0≤n) (hx : 0≤x) (hr : 0<R) (hk : 0≤k)
    (size : k*R ≤ C*n)
    (tail : (∑ i, excess (f i) (A*C*R*x)^2) ≤ A^2*C*n*(D*x)^2) :
    k*∑ i, (f i)^2 ≤ (2*A*C^2)*(n*x)*(∑ i, f i) + (A^2*C^2)*D^2*(n*x)^2/R := by
  have s := sum_nonneg (s:=univ) (fun i _ => hf i)
  have u := mul_le_mul_of_nonneg_left
    ((sum_charge f hf (A*C*R*x)).trans (add_le_add le_rfl tail)) hk
  refine u.trans ?_
  rw [mul_add]
  apply add_le_add
  · linarith only [mul_le_mul_of_nonneg_right size
      (show 0≤2*A*C*x*(∑ i, f i) by positivity)]
  · rw [le_div_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_right size
      (show 0≤A^2*C*n*(D*x)^2 by positivity)]

theorem squares {I : Type} [Fintype I] (f : I → ℝ) (hf : ∀ i, 0≤f i)
    (ha : 0≤A) (hc : 0≤C) (hn : 0≤n) (hx : 0≤x) (hr : 0<R) (hk : 0≤k)
    (size : k*R ≤ C*n)
    (tail : (∑ i, excess (f i) (A*C*R*x)^2) ≤ A^2*C*n*(D*x)^2)
    (h1 : 2*A*C^2 ≤ B) (h2 : A^2*C^2 ≤ B) :
    k*∑ i, (f i)^2 ≤ B*((n*x)*(∑ i, f i) + D^2*(n*x)^2/R) := by
  apply (lost f hf ha hc hn hx hr hk size tail).trans
  rw [mul_add B,← mul_div_assoc,← mul_assoc B (D^2)]
  have s := sum_nonneg (s:=univ) (fun i _ => hf i)
  apply add_le_add
  · linarith only [mul_le_mul_of_nonneg_right h1 (show 0≤n*x*(∑ i, f i) by positivity)]
  · apply div_le_div_of_nonneg_right _ hr.le
    linarith only [mul_le_mul_of_nonneg_right h2 (show 0≤D^2*(n*x)^2 by positivity)]

end AtgCheck.Halving
