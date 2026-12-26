import AtgCheck.AppProjectLaw

/-! Right derivatives of call payoffs recover strict tail probabilities,
including a possible atom exactly at the strike. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

open scoped RealInnerProductSpace
open MeasureTheory
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def digital (y z h : ℝ) := (max 0 (y-z) - max 0 (y-(z+h))) / h

lemma digital_bound (y z : ℝ) {h : ℝ} (hh : 0 < h) : ‖digital y z h‖ ≤ 1 := by
  rw [digital,Real.norm_eq_abs,abs_le,le_div_iff₀ hh,div_le_iff₀ hh]
  grind

lemma digital_limit (y z : ℝ) :
    Tendsto (digital y z) (𝓝[>] 0) (𝓝 (if z < y then 1 else 0)) := by
  by_cases h : z < y
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with t ht
    have gt := ht.1
    have lt := ht.2
    rw [digital,if_pos h,max_eq_right (by linarith),max_eq_right (by linarith),
      eq_div_iff gt.ne']
    ring
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : 0 < t := ht
  rw [digital,if_neg h,max_eq_left (by linarith),max_eq_left (by linarith),sub_self,zero_div]

lemma digital_deriv (z : ℝ) :
    Tendsto (fun h => (softplus (-z) - softplus (-(z+h))) / h)
      (𝓝[>] 0) (𝓝 ((1 + Real.exp z)⁻¹)) := by
  have t : HasDerivAt (fun x => -softplus (-x)) ((1 + Real.exp z)⁻¹) z := by
    have d := ((((hasDerivAt_id' z).neg.exp).const_add 1).log (by positivity)).neg
    rw [show (1 + Real.exp z)⁻¹ = -(Real.exp (-z) * -1 / (1 + Real.exp (-z))) by
      rw [Real.exp_neg]; field_simp; ring]
    exact d
  refine t.tendsto_slope_zero_right.congr fun h => ?_
  rw [smul_eq_mul,div_eq_mul_inv,neg_sub_neg,mul_comm]

lemma tail_of_calls {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    (Y : X → ℝ) (m : Measurable Y) (hY : Integrable Y ν)
    (h : ∀ z, (∫ w, max 0 (Y w - z) ∂ν) = softplus (-z)) (z : ℝ) :
    ν.real {w | z < Y w} = (1 + Real.exp z)⁻¹ := by
  have e : MeasurableSet {w | z < Y w} := measurableSet_lt measurable_const m
  have t : Tendsto (fun a => ∫ w, digital (Y w) z a ∂ν) (𝓝[>] 0)
      (𝓝 (∫ w, {w | z < Y w}.indicator 1 w ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun a => ?_) ?_ (integrable_const _) (ae_of_all _ fun w => ?_)
    · unfold digital; fun_prop
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact ae_of_all _ fun w => digital_bound (Y w) z ha
    simpa [Set.indicator] using digital_limit (Y w) z
  rw [integral_indicator_one e] at t
  refine tendsto_nhds_unique t ((digital_deriv z).congr ?_)
  have i (x : ℝ) : Integrable (fun w => max 0 (Y w - x)) ν :=
    (integrable_const _).sup (hY.sub (integrable_const _))
  intro a
  rw [show (fun w => digital (Y w) z a) =
    (fun w => (max 0 (Y w - z) - max 0 (Y w - (z+a)))/a) from rfl,
    integral_div,integral_sub (i _) (i _),h,h]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def Tails (ν : Measure E) := ∀ x : E, ‖x‖ = 1 → ∀ z : ℝ,
  ν.real {w | z < ⟪w,x⟫} = (1 + Real.exp z)⁻¹

structure Logistic (ν : Measure E) : Prop where
  prob : IsProbabilityMeasure ν
  moment : Integrable (fun z => z) ν
  tails : Tails ν

lemma Anchored.logistic {μ : Measure (Directions E)} [IsFiniteMeasure μ] (h : Anchored μ) :
    Logistic (distribution μ) := by
  let := h.probability
  refine ⟨h.probability,h.moment,fun x hx =>
    tail_of_calls (fun w => ⟪w,x⟫) (by fun_prop) (h.moment.inner_const x) ?_⟩
  intro z
  have nz : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  simpa [stopLoss,nz,hx,sub_eq_add_neg] using h.stop x (-z)

end AtgCheck.Scored
