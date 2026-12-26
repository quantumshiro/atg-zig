import AtgCheck.RefinedSlots

/-! Iterating the losses in (10.3), with the local variance and
correction terms retained in the additive part of (10.4). -/
noncomputable section
namespace AtgCheck.Dose
open Finset
open scoped Classical

lemma losses {q : ℝ} (hq : 0 ≤ q) (q1 : q ≤ 1)
    (u e : ℕ → ℝ) (n : ℕ) (pos : ∀ i < n, 0≤e i)
    (le : ∀ i < n, u (i+1) ≤ q*u i + e i) :
    u n ≤ q^n * u 0 + ∑ i ∈ range n, e i := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i h => pos i (by omega)) (fun i h => le i (by omega))
    have nn := sum_nonneg (s:=range n) (f:=e) fun i h => pos i (by simp at h;omega)
    rw [pow_succ,sum_range_succ]
    linear_combination le n (by omega) + mul_le_mul_of_nonneg_left ih hq +
      mul_le_mul_of_nonneg_right q1 nn

open Poincare

theorem block (d c : ℕ) (u e : ℕ → ℝ) {y z : ℝ} (base : 0 ≤ u 0)
    (pos : ∀ i < number d c, 0≤e i)
    (small : ∀ i < number d c, u (i+1) ≤ Shrink.rho (63/32)*u i + e i)
    (finish : y ≤ restoreFactor d c*u (number d c)+z) :
    y ≤ 1/4*u 0 + (restoreFactor d c * (∑ i ∈ range (number d c), e i) + z) := by
  have h := losses (by norm_num [Shrink.rho] : 0 ≤ Shrink.rho (63/32))
    Shrink.uniform.2.le u e (number d c) pos small
  have h0 : 0 ≤ restoreFactor d c := by unfold restoreFactor;positivity
  linear_combination finish + mul_le_mul_of_nonneg_left h h0 +
    mul_le_mul_of_nonneg_right (reduction d c) base

/-- The reference count n is the start count of the whole run.
F i is the sum of squared correction counts within block i. -/
theorem decay (r : ℕ) (y F : ℕ → ℝ) {a m n : ℝ}
    (ha : 0≤a) (hm : 0≤m) (hn : 0≤n) (hy : 0≤y 0) (hf : ∀ i < r, 0≤F i)
    (step : ∀ i < r, y (i+1)^2 ≤ 1/4*y i^2 + a^2*((n*m)^2+n*F i)) :
    y r ≤ (1/2)^r * y 0 + (a*(r+1))*(n*m + Real.sqrt (n*∑ i ∈ range r, F i)) := by
  let Z := n*∑ i ∈ range r, F i
  have zn : 0≤Z := mul_nonneg hn (sum_nonneg fun i h => hf i (mem_range.mp h))
  let U := (1/2)^r * y 0
  let V := n*m
  have up : 0≤U := by unfold U;positivity
  have vp : 0≤V := mul_nonneg hn hm
  have t := losses (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (fun i => y i^2) (fun i => a^2*((n*m)^2+n*F i)) r
    (fun i h => by have := hf i h; positivity) step
  simp only [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at t
  have b : y r ^2 ≤ U^2 + a^2*(r*V^2+Z) := by
    rw [show U^2 = (1/4)^r * y 0^2 by
      unfold U
      rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
      norm_num]
    exact t
  have p : (r:ℝ)*V^2+Z ≤ (r+1:ℝ)^2*(V+Real.sqrt Z)^2 := by
    have h1 : (r:ℝ) ≤ (r+1:ℝ)^2 := by nlinarith
    have h2 : 1 ≤ (r+1:ℝ)^2 := by nlinarith
    have c := mul_le_mul_of_nonneg_right h1 (sq_nonneg V)
    have e := mul_le_mul_of_nonneg_right h2 zn
    have z := mul_nonneg (sq_nonneg (r+1:ℝ)) (mul_nonneg vp (Real.sqrt_nonneg Z))
    rw [add_sq V,Real.sq_sqrt zn]
    linarith
  change y r ≤ U + a*(r+1)*(V+Real.sqrt Z)
  apply le_of_sq_le_sq _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left p (sq_nonneg a),
    show 0≤U*(a*(r+1)*(V+Real.sqrt Z)) by positivity]

end AtgCheck.Dose
