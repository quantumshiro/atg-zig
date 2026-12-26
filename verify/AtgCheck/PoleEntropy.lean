import AtgCheck.PerCopy
import OAI.NumberTheory.Transcendence.TensorRate.Copy.Basic

/-! Split the mass left after divisibility evenly between the main
letter and the norm correction. A logarithmic price loss suffices. -/
noncomputable section
namespace AtgCheck.Poles
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology


lemma tail {x : ℝ} (h : 0 ≤ x) (le : x ≤ 1) : entr x ≤ 2*(1-x) := by
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have l := Real.log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num)
    rw [Real.log_inv] at l
    linarith
  rcases h.eq_or_lt with e|p
  · norm_num [← e,entr]
  have z := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at z
  have d := mul_le_mul_of_nonneg_left z h
  rw [mul_sub,mul_inv_cancel₀ p.ne',mul_one] at d
  unfold entr Real.logb
  have hp : 0 < Real.log 2 := by linarith
  rw [← mul_div_assoc,div_le_iff₀ hp]
  nlinarith only [d,mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr h2)]

def fraction (B n : ℝ) := 4*n/(B+4*n)
def overhead (B n : ℝ) := 1 + Real.logb 2 (1+B/n)

lemma logs {B n : ℝ} (hb : 0 ≤ B) (hn : 0 < n) : 1 ≤ overhead B n := by
  exact le_add_of_nonneg_right (Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (by positivity)))

lemma left {B n : ℝ} (hb : 0 ≤ B) (hn : 0 < n) :
    0 < fraction B n ∧ fraction B n ≤ 1 ∧ 1 - fraction B n = B/(B+4*n) := by
  unfold fraction
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith),
    by field_simp; ring⟩

lemma cost {B n : ℝ} (hb : 0 ≤ B) (hn : 0 < n) :
    let t := fraction B n
    entropy (t/2) (1-t) ≤ t/2 * (6*overhead B n) := by
  intro t
  have ht : 0 < t := (left hb hn).1
  have hu : t ≤ 1 := (left hb hn).2.1
  have e := tail (sub_nonneg.mpr hu) (by linarith)
  have bound : (t/2)⁻¹ ≤ 2*(1+B/n) := by
    unfold t fraction
    field_simp
    linarith
  have log := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) bound
  rw [Real.logb_inv,Real.logb_mul (by norm_num) (by positivity),Real.logb_self_eq_one (by norm_num)] at log
  unfold entropy
  rw [show 1-t/2-(1-t)=t/2 by ring]
  have s := logs hb hn
  unfold overhead at s ⊢
  unfold entr at *
  nlinarith only [e,mul_le_mul_of_nonneg_left log ht.le,mul_le_mul_of_nonneg_left s ht.le]


lemma room {n : ℕ} {B e : ℝ} (hn : 0 < n) (hb : 0 ≤ B)
    (he : 0 ≤ e) (hs : e ≤ ((2:ℝ)^(3*n))⁻¹) (large : overhead B n < n) :
    Real.logb 2 (1+3*e) ≤ fraction B n / 2 := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have log := logs hb pn
  have two : 2 ≤ n := by
    have lt : 1 < (n:ℝ) := log.trans_lt large
    exact_mod_cast lt
  have step : 12 ≤ (2:ℝ)^(2*n) :=
    (show 12 ≤ (2:ℝ)^4 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have bound : 1 + B/n ≤ (2:ℝ)^n := by
    rw [← Real.rpow_natCast,← Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    unfold overhead at large
    linarith
  have inv : ((2:ℝ)^n)⁻¹ ≤ fraction B n := by
    have le : (fraction B n)⁻¹ ≤ 1+B/n := by
      unfold fraction
      field_simp
      linarith
    exact inv_le_comm₀ (by positivity) (left hb pn).1 |>.mpr (le.trans bound)
  have first := PerCopy.rate_le (q := 1) he (le_refl 0) zero_lt_one
  simp [PerCopy.errorRate] at first
  apply first.trans
  apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 6)).trans
  apply le_trans _ (div_le_div_of_nonneg_right inv (by norm_num : (0:ℝ) ≤ 2))
  rw [show 3*n=2*n+n by omega,pow_add]
  field_simp
  linarith

end AtgCheck.Poles
