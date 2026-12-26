import AtgCheck.AppScoredTail

/-! Correct the truncated series by the exact omitted mean. Both
radii approach the infinite-series radius in mean absolute error. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


def corrected (m : ℕ) (x : Ω) := partialSum m x + correction m
def approx (m : ℕ) (x : Ω) := Real.sqrt (2 * corrected m x)
def bound (x : Ω) := 1 + series x + Real.pi^2 / 6

variable {m n : ℕ}

lemma corrected_sub (h : m ≤ n) (x : Ω) :
    corrected n x - corrected m x = fluctuation m n x := by
  rw [fluctuation,window_mean,window,Finset.sum_apply,sum_Ico_eq_sub _ h,sum_Ico_eq_sub _ h]
  unfold corrected partialSum correction
  ring

lemma corrected_first (hm : 0 < m) : ∀ᵐ x ∂iid, x 0 ≤ corrected m x := by
  filter_upwards [positive] with x hx
  have h : term 0 x ≤ partialSum m x :=
    single_le_sum (f := fun j => term j x) (fun j _ => hx j) (mem_range.mpr hm)
  have t : term 0 x = x 0 := by simp [term]
  exact t.symm.trans_le (h.trans (le_add_of_nonneg_right (correction_nonneg _)))

lemma corrected_converges : ∀ᵐ x ∂iid, Tendsto (fun n => corrected n x) atTop (𝓝 (series x)) := by
  filter_upwards [converges] with x hx
  have t := hx.hasSum.tendsto_sum_nat.add
    (tendsto_const_nhds (x := Real.pi^2/6) |>.sub basel.tendsto_sum_nat)
  simpa only [sub_self,add_zero,corrected,partialSum,correction,series] using t

lemma approx_converges : ∀ᵐ x ∂iid, Tendsto (fun n => approx n x) atTop (𝓝 (radial x)) :=
  corrected_converges.mono (fun _ hx => (hx.const_mul 2).sqrt)

lemma bound_int : Integrable bound iid := ((integrable_const _).add series_int).add (integrable_const _)

lemma approx_dom (n : ℕ) : ∀ᵐ x ∂iid, ‖approx n x‖ ≤ bound x := by
  filter_upwards [positive,converges] with x hx hs
  have a : 0 ≤ corrected n x := add_nonneg (sum_nonneg fun j _ => hx j) (correction_nonneg _)
  have c : correction n ≤ Real.pi^2/6 := sub_le_self _ (sum_nonneg fun _ _ => by positivity)
  have e : partialSum n x ≤ series x := hs.sum_le_tsum _ (fun j _ => hx j)
  unfold approx bound
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (show Real.sqrt (2 * corrected n x) ≤ 1 + corrected n x from
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (corrected n x)]⟩).trans ?_
  rw [corrected,add_assoc]
  exact add_le_add_right (add_le_add e c) _

lemma approx_meas (m : ℕ) : Measurable (approx m) :=
  (((partial_meas m).add_const (correction m)).const_mul 2).sqrt

lemma approx_int (m : ℕ) : Integrable (approx m) iid :=
  bound_int.mono' (approx_meas m).aestronglyMeasurable (approx_dom m)

lemma ratio_bound {a b y : ℝ} (hy : 0 < y) (ha : y ≤ a) (hb : y ≤ b) :
    |Real.sqrt (2*a) - Real.sqrt (2*b)| ≤ |a-b| * (Real.sqrt y)⁻¹ / Real.sqrt 2 := by
  have pa : 0 < a := hy.trans_le ha
  have pb : 0 < b := hy.trans_le hb
  let u := Real.sqrt (2*a)
  let v := Real.sqrt (2*b)
  have d : 2 * (Real.sqrt 2 * Real.sqrt y) ≤ u + v := by
    rw [← Real.sqrt_mul (by norm_num),two_mul]
    exact add_le_add (Real.sqrt_le_sqrt (by gcongr)) (Real.sqrt_le_sqrt (by gcongr))
  have e : |u-v| * (u+v) = 2 * |a-b| := by
    have h : (u-v)*(u+v) = 2 * (a-b) := by
      rw [mul_comm,← sq_sub_sq]
      unfold u v
      rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      ring
    have g := congrArg abs h
    rwa [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ u+v by unfold u v; positivity),
      abs_of_pos (by norm_num : (0:ℝ) < 2)] at g
  rw [← div_eq_mul_inv,div_div,le_div_iff₀ (by positivity)]
  linarith only [e,mul_le_mul_of_nonneg_left d (abs_nonneg (u-v))]

end AtgCheck.Scored.Mixture
