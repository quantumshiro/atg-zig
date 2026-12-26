import AtgCheck.AppScoredLipschitz

/-! Real iid concentration for any compact column bodies. The
spatial radius bounds only the projected positions. -/
noncomputable section
namespace AtgCheck.Scored.Mixture
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical RealInnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
variable {K I R : Type} [Field K] [Fintype I] [Fintype R] {v : Columns K I R} (hv : spans v)
  (b : I → Pos E) {ρ : ℝ}


variable {c : ℝ} {f : E → ℝ} {p m : ℕ} {α : ℝ}

theorem Control.variance_le (g : Control c f) (m : ℕ) :
    MemLp (evaluate f m) 2 (joint E) ∧
    variance (evaluate f m) (joint E) ≤ c^2 * (Real.pi^2 / 3 * (Module.finrank ℝ E:ℝ)) := by
  let h (w) := evaluate f m w - f 0
  let u (w : Ω × E) := c * ‖sample m w‖
  have a : MemLp u 2 (joint E) := (sample_mem m).norm.const_mul _
  have l (w : Ω × E) : |h w| ≤ u w := by
    simpa only [h,u,evaluate,sub_zero] using g (sample m w) 0
  have i : Integrable (evaluate f m) (joint E) := g.integrable (sample_int m)
  have hf : Integrable h (joint E) := i.sub (integrable_const _)
  have t := a.mono hf.aestronglyMeasurable (Eventually.of_forall fun w => by
    simpa only [Real.norm_eq_abs] using (l w).trans (le_abs_self _))
  refine ⟨?_,?_⟩
  · have e : evaluate f m = h + (fun _ => f 0) := funext fun _ => (sub_add_cancel _ _).symm
    rw [e]
    exact t.add (memLp_const _)
  rw [← variance_sub_const i.aestronglyMeasurable (f 0)]
  refine (variance_le_expectation_sq hf.aestronglyMeasurable).trans ?_
  have d : (∫ w, (h w)^2 ∂joint E) ≤ ∫ w, (u w)^2 ∂joint E :=
    integral_mono ((memLp_two_iff_integrable_sq t.aestronglyMeasurable).mp t)
      ((memLp_two_iff_integrable_sq a.aestronglyMeasurable).mp a)
      (fun w => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (l w) 2)
  refine d.trans_eq ?_
  simp only [u,mul_pow]
  rw [integral_const_mul,sample_energy]

variable {P : I → Set (Pos E)} (H : ∀ i, Body (P i)) (h : ∀ i, ∀ q ∈ P i, ‖q.1‖ ≤ ρ)

include H h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma body_control :
    Control (Fintype.card R * ρ) (bodyMax hv P) := by
  have u (z w : E) : bodyMax hv P z ≤ bodyMax hv P w + Fintype.card R * ρ * ‖z-w‖ := by
    rw [mul_assoc]
    refine optimum_dist hv fun i => ?_
    obtain ⟨q,hq,e⟩ := (H i).peak z
    rw [e]
    refine le_trans ?_ (add_le_add_left ((H i).le hq w) _)
    have t := (real_inner_le_norm (z-w) q.1).trans
      (mul_le_mul_of_nonneg_left (h i q hq) (norm_nonneg _))
    rw [inner_sub_left,mul_comm] at t
    unfold pay
    linarith
  intro z w
  have a := u z w
  have d := u w z
  rw [norm_sub_rev] at d
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem body_confidence (hρ : 0 ≤ ρ) (hm : 0 < m) (hp : 0 < p) (ha : 0 < α) :
    batch (joint E) p {w |
      radius (Fintype.card R) (Module.finrank ℝ E) p m ρ α <
        |average (evaluate (opposite (bodyMax hv P)) m) w - bodyMean (vectorLaw E) hv P|} ≤
      ENNReal.ofReal α := by
  have g := body_control hv H h
  obtain ⟨mem,le⟩ := g.opposite.variance_le m
  refine le_trans (measure_mono ?_) (batch_confidence mem le hp ha)
  intro w hw
  have y := g.bias (by positivity) hm
  have t := abs_sub_le (average (evaluate (opposite (bodyMax hv P)) m) w)
    (∫ w, evaluate (opposite (bodyMax hv P)) m w ∂joint E)
    (∫ z, bodyMax hv P z ∂vectorLaw E)
  simp only [Set.mem_ofPred_eq,radius,biasBound,varianceBound,bodyMean] at hw ⊢
  linarith

end AtgCheck.Scored.Mixture
