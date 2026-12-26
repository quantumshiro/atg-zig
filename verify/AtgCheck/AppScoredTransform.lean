import AtgCheck.AppScoredSeries

/-! The Laplace transform of the exponential series. Independence
gives the finite product and dominated convergence gives its limit. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def attenuation (u : ℝ) (j : ℕ) (y : ℝ) := Real.exp (-(u^2 / ((j:ℝ)+1)^2) * y)

lemma attenuation_meas (u : ℝ) (j : ℕ) : Measurable (attenuation u j) := by
  unfold attenuation
  fun_prop

lemma attenuation_mean (u : ℝ) (j : ℕ) :
    (∫ x, attenuation u j (x j) ∂iid) = (1 + u^2 / ((j:ℝ)+1)^2)⁻¹ :=
  (coordinate j (attenuation_meas u j)).trans (noise_laplace (by positivity))

lemma attenuation_product (u : ℝ) (n : ℕ) (x : Ω) :
    Real.exp (-(u^2) * partialSum n x) = ∏ j : Fin n, attenuation u j (x j) := by
  rw [partialSum,mul_sum,Real.exp_sum]
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun j _ => ?_
  unfold attenuation term
  congr 1
  ring

lemma finite_transform (u : ℝ) (n : ℕ) :
    (∫ x, Real.exp (-(u^2) * partialSum n x) ∂iid) = (factors u n)⁻¹ := by
  have h := iid_independent.precomp (g := fun j : Fin n => j.val) Fin.val_injective
  have p := h.integral_fun_prod_comp (f := fun j : Fin n => attenuation u j)
    (fun j => (measurable_pi_apply j.val).aemeasurable)
    (fun j => (attenuation_meas _ _).aestronglyMeasurable)
  simp only [attenuation_product]
  rw [p]
  simp only [attenuation_mean,factors,prod_inv_distrib]
  rw [← Fin.prod_univ_eq_prod_range]

theorem transform (u : ℝ) :
    (∫ x, Real.exp (-(u^2) * series x) ∂iid) = ratio u := by
  have t := product_limit u
  simp only [← finite_transform] at t
  refine tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence (F := fun n x => Real.exp (-(u^2) * partialSum n x))
      (fun _ => 1) (fun n => ((partial_meas n).const_mul (-(u^2))).exp.aestronglyMeasurable)
      (integrable_const _) ?_ ?_) t
  · intro n
    filter_upwards [positive] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sum_nonneg (fun _ _ => hx _))
  filter_upwards [converges] with x hx
  exact (hx.hasSum.tendsto_sum_nat.const_mul (-(u^2))).rexp

end AtgCheck.Scored.Mixture
