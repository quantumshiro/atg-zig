import AtgCheck.AppScoredNoise
import Mathlib.NumberTheory.ZetaValues

/-! The positive exponential series converges almost surely and in
mean. The exact omitted mean is the correction used by the sampler. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def term (j : ℕ) (x : Ω) := x j / ((j:ℝ) + 1) ^ 2

def partialSum (n : ℕ) (x : Ω) := ∑ j ∈ range n, term j x

def series (x : Ω) := ∑' j, term j x

lemma term_meas (j : ℕ) : Measurable (term j) := (measurable_pi_apply j).div_const _

lemma series_meas : Measurable series := Measurable.tsum term_meas

lemma partial_meas (n : ℕ) : Measurable (partialSum n) :=
  Finset.measurable_fun_sum _ (fun j _ => term_meas j)

lemma term_int (j : ℕ) : Integrable (term j) iid :=
  (Integrable.of_integral_ne_zero (show (∫ x, x j ∂iid) ≠ 0 by rw [iid_mean]; exact one_ne_zero)).div_const _

lemma term_mean (j : ℕ) : (∫ x, term j x ∂iid) = 1 / ((j:ℝ)+1)^2 := by
  unfold term
  rw [integral_div,iid_mean]

lemma positive : ∀ᵐ x ∂iid, ∀ j, 0 ≤ term j x := by
  filter_upwards [iid_pos] with x hx j
  exact div_nonneg (hx j).le (sq_nonneg _)

lemma absolute_mean (j : ℕ) : (∫ x, ‖term j x‖ ∂iid) = 1 / ((j:ℝ)+1)^2 := by
  rw [← term_mean]
  exact integral_congr_ae (positive.mono fun _ h => Real.norm_of_nonneg (h j))

lemma basel : HasSum (fun j : ℕ => 1 / ((j:ℝ)+1)^2) (Real.pi ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

lemma series_mean : (∫ x, series x ∂iid) = Real.pi ^ 2 / 6 := by
  have h : Summable (fun j => ∫ x, ‖term j x‖ ∂iid) := by
    simp only [absolute_mean]
    exact basel.summable
  have t := integral_tsum_of_summable_integral_norm term_int h
  simp only [term_mean,basel.tsum_eq] at t
  exact t.symm

lemma series_int : Integrable series iid := by
  apply Integrable.of_integral_ne_zero
  rw [series_mean]
  positivity

theorem converges : ∀ᵐ x ∂iid, Summable (fun j => term j x) := by
  have h (j : ℕ) :
      (∫⁻ x, ‖term j x‖ₑ ∂iid) = ENNReal.ofReal (1 / ((j:ℝ)+1)^2) := by
    rw [← absolute_mean]
    exact lintegral_coe_eq_integral (fun x => ‖term j x‖₊) (term_int j).norm
  have u : (∫⁻ x, ∑' j, ‖term j x‖ₑ ∂iid) ≠ ∞ := by
    rw [lintegral_tsum fun j => (term_meas j).enorm.aemeasurable]
    simp only [h,← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) basel.summable]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum (fun j => (term_meas j).enorm)) u] with x hx
  exact Summable.of_norm (NNReal.summable_coe.mpr
    ((ENNReal.tsum_coe_ne_top_iff_summable (f := fun j => ‖term j x‖₊)).mp hx.ne))

lemma series_nonneg : ∀ᵐ x ∂iid, 0 ≤ series x :=
  positive.mono fun _ h => tsum_nonneg h

def correction (n : ℕ) := Real.pi ^ 2 / 6 - ∑ j ∈ range n, 1 / ((j:ℝ)+1)^2

theorem omitted_mean (n : ℕ) : (∫ x, series x - partialSum n x ∂iid) = correction n := by
  have h : Integrable (partialSum n) iid := integrable_finsetSum _ (fun j _ => term_int j)
  rw [integral_sub series_int h,series_mean]
  simp only [partialSum,integral_finsetSum _ (fun j _ => term_int j),term_mean,correction]

lemma correction_nonneg (n : ℕ) : 0 ≤ correction n :=
  sub_nonneg.mpr ((basel.summable.sum_le_tsum (range n) (by intros; positivity)).trans_eq basel.tsum_eq)

end AtgCheck.Scored.Mixture
