import AtgCheck.AppScoredRadius

/-! The expected radius error is O(m^(-3/2)). This is independent
of the number of Monte Carlo trials. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


variable {m n : ℕ}

lemma finite_radius (hm : 0 < m) (h : m ≤ n) :
    (∫ x, |approx n x - approx m x| ∂iid) ≤ Real.sqrt (Real.pi / (6*(m:ℝ)^3)) := by
  let f (x) := |fluctuation m n x|
  have ind := fluctuation_indep hm n
  have a : Integrable f iid := ((fluctuation_mem m n).integrable (by norm_num)).abs
  have c : (∫ x, |approx n x - approx m x| ∂iid) ≤ ∫ x, (f * early) x / Real.sqrt 2 ∂iid := by
    refine integral_mono_ae ((approx_int n).sub (approx_int m)).abs
      ((ind.integrable_mul a early_int).div_const _) ?_
    filter_upwards [iid_pos,corrected_first (hm.trans_le h),corrected_first hm] with x hx ha hb
    have e := ratio_bound (hx 0) ha hb
    rw [corrected_sub h] at e
    exact e
  refine c.trans ?_
  rw [integral_div,ind.integral_mul_eq_mul_integral a.aestronglyMeasurable
    early_int.aestronglyMeasurable,early_mean]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (fluctuation_bound hm h) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  rw [← Real.sqrt_mul (by positivity),← Real.sqrt_div (by positivity)]
  exact le_of_eq (congrArg Real.sqrt (by ring))

lemma radius_limit (m : ℕ) :
    Tendsto (fun n => ∫ x, |approx n x - approx m x| ∂iid) atTop
      (𝓝 (∫ x, |radial x - approx m x| ∂iid)) := by
  refine tendsto_integral_of_dominated_convergence
    (F := fun n x => |approx n x - approx m x|) (fun x => bound x + ‖approx m x‖)
    (fun n => ((approx_int n).sub (approx_int m)).abs.aestronglyMeasurable)
    (bound_int.add (approx_int m).norm) ?_ ?_
  · intro n
    filter_upwards [approx_dom n] with x hx
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add_left hx _)
  filter_upwards [approx_converges] with x hx
  exact (hx.sub_const _).abs

theorem radius_error (hm : 0 < m) :
    (∫ x, |radial x - approx m x| ∂iid) ≤ Real.sqrt (Real.pi / (6*(m:ℝ)^3)) :=
  le_of_tendsto (radius_limit m) ((eventually_ge_atTop m).mono fun _ h => finite_radius hm h)

end AtgCheck.Scored.Mixture
