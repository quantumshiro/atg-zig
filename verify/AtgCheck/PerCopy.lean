import AtgCheck.Published
import Mathlib.Topology.Instances.EReal.Lemmas

/-! The finite losses and the limit argument in Corollary 1.2. We separate
the hypothesis (1.1) from its analytic consequences. No sequence of
approximants is assumed to have a convergent price. -/
namespace AtgCheck.PerCopy
open Filter Topology

noncomputable def errorRate (e b q : ℝ) : ℝ :=
  Real.logb 2 (1 + 3*e) + b / (b+q)

/-- α+β ≤ 6ε + b/q. -/
theorem rate_le {e b q : ℝ} (he : 0 ≤ e) (hb : 0 ≤ b) (hq : 0 < q) :
    errorRate e b q ≤ 6*e + b/q := by
  unfold errorRate
  apply add_le_add
  · have ht : 1/2 ≤ Real.log 2 := by
      have l := Real.log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num)
      rw [Real.log_inv] at l
      linarith
    rw [Real.logb, div_le_iff₀ (by linarith : 0 < Real.log 2)]
    nlinarith [Real.log_le_sub_one_of_pos (x := 1 + 3*e) (by positivity)]
  · exact div_le_div_of_nonneg_left hb hq (le_add_of_nonneg_left hb)

/-- Coarse version of the entropy contribution in (1.1). -/
lemma log_three_le : Real.logb 2 3 ≤ 2 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
  norm_num

/-- N is the power, A is diameter times log₂ of the one-copy entry
count, D is the width and z is the log price of the approximant. -/
theorem finite {N w z A D t r : ℝ} (hN : 0 < N) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hr : 0 ≤ r) (ht : t ≤ r) (hs : r ≤ 1/2)
    (h : (1-t)*(N*w-z) ≤ t*(N*A) + D*Real.logb 2 3) :
    w - 2*(r*A + 2*D*(1/N)) ≤ z/N := by
  have nonneg : 0 ≤ r*(N*A) + D*2 := by positivity
  have a : (1-t)*(N*w-z) ≤ r*(N*A) + D*2 :=
    h.trans (add_le_add (mul_le_mul_of_nonneg_right ht (by positivity))
      (mul_le_mul_of_nonneg_left log_three_le hD))
  have k : N*w-z ≤ 2*(r*(N*A) + D*2) := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-t)
    exact a.trans (by nlinarith [mul_nonneg (show 0 ≤ 1/2-t by linarith) nonneg])
  field_simp
  linarith

/-- When each normalized error, the selector rate and 1/N are bounded by
δ ≤ 1/16, the loss per copy is at most (14A + 5D)δ. -/
theorem modulus {N w z W A D e b q B δ : ℝ} (hN : 0 < N) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (he : 0 ≤ e) (hb : 0 ≤ b) (hq : 0 < q) (hed : e ≤ δ)
    (hbd : b/q ≤ δ) (hnd : 1/N ≤ δ) (hB : B/N ≤ δ) (hd : δ ≤ 1/16)
    (h : (1-errorRate e b q)*(N*w-z) ≤ errorRate e b q*(N*A) + D*Real.logb 2 3)
    (hu : z ≤ W + D*B) :
    w - (14*A+5*D)*δ ≤ W/N := by
  have r : 0 ≤ δ := he.trans hed
  have e' := finite hN hA hD (r := 7*δ) (by positivity)
    ((rate_le he hb hq).trans (by linarith)) (by linarith) h
  have a := div_le_div_of_nonneg_right hu hN.le
  rw [add_div, mul_div_assoc] at a
  linarith [mul_le_mul_of_nonneg_left hB hD, mul_le_mul_of_nonneg_left hnd hD]

variable {e b q z W B : ℕ → ℝ} {w A D : ℝ}

/-- The stability inequality at each power. The antecedent permits finitely
many exceptional powers and applies only when the denominator is positive. -/
def Stability (w A D : ℝ) (e b q z : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, errorRate (e n) (b n) (q n) < 1 →
    (1-errorRate (e n) (b n) (q n))*(n*w-z n) ≤
      errorRate (e n) (b n) (q n)*(n*A) + D*Real.logb 2 3

/-- Corollary 1.2 with the overhead of a sum of 2^(B n) terms. Take
W = z and B = 0 for its first assertion. The extended-real liminf also
handles sequences of unbounded wire costs. -/
theorem lower (hA : 0 ≤ A) (hD : 0 ≤ D)
    (he : ∀ n, 0 ≤ e n) (hb : ∀ n, 0 ≤ b n) (hq : ∀ n, 0 < q n)
    (es : Tendsto e atTop (𝓝 0))
    (bs : Tendsto (fun n => b n / q n) atTop (𝓝 0))
    (ss : Tendsto (fun n : ℕ => B n / n) atTop (𝓝 0))
    (h : Stability w A D e b q z) (hu : ∀ᶠ n : ℕ in atTop, z n ≤ W n + D * B n) :
    (w : EReal) ≤ liminf (fun n : ℕ => ((W n / n : ℝ) : EReal)) atTop := by
  let r (n : ℕ) := 6*e n + b n / q n
  let loss (n : ℕ) := w - 2*(r n*A + 2*D*(1/(n:ℝ))) - D * (B n / n)
  have tr : Tendsto r atTop (𝓝 0) := by
    simpa using (es.const_mul 6).add bs
  have tl : Tendsto loss atTop (𝓝 w) := by
    have t : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    simpa [loss] using (tendsto_const_nhds (x := w) |>.sub
      (((tr.mul_const A).add (t.const_mul (2*D))).const_mul 2)).sub (ss.const_mul D)
  have le : ∀ᶠ n in atTop, ((loss n : ℝ) : EReal) ≤ ((W n / n : ℝ) : EReal) := by
    filter_upwards [h, hu, tr.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
      eventually_gt_atTop 0] with n hn hn' rs pos
    have n0 : 0 < (n:ℝ) := by exact_mod_cast pos
    have hr : 0 ≤ r n := add_nonneg (mul_nonneg (by norm_num) (he n)) (div_nonneg (hb n) (hq n).le)
    have a : errorRate (e n) (b n) (q n) ≤ r n := rate_le (he n) (hb n) (hq n)
    have v := finite n0 hA hD hr a rs (hn (by linarith))
    have u := div_le_div_of_nonneg_right hn' n0.le
    rw [add_div, mul_div_assoc] at u
    rw [EReal.coe_le_coe_iff]
    exact sub_le_iff_le_add.mpr (v.trans u)
  exact (EReal.tendsto_coe.mpr tl).liminf_eq.ge.trans (liminf_le_liminf le)

theorem price (hA : 0 ≤ A) (hD : 0 ≤ D)
    (he : ∀ n, 0 ≤ e n) (hb : ∀ n, 0 ≤ b n) (hq : ∀ n, 0 < q n)
    (es : Tendsto e atTop (𝓝 0))
    (bs : Tendsto (fun n => b n / q n) atTop (𝓝 0))
    (h : Stability w A D e b q z) :
    (w : EReal) ≤ liminf (fun n : ℕ => ((z n / n : ℝ) : EReal)) atTop :=
  lower (B := fun _ => 0) hA hD he hb hq es bs
    (by simp) h (by simp)

end AtgCheck.PerCopy
