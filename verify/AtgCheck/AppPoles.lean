import AtgCheck.AppSupporting

/-! Vertical mass, negative hemisphere and equator. A single finite
orthonormal basis suffices, also in dimension zero. -/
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

def ξ (u : Directions E) : E := (u : Eu E).ofLp.1
def τ (u : Directions E) : ℝ := (u : Eu E).ofLp.2
def hinge (q : Pos E) : Profile E := envelope (insert_nonempty 0 {q})

omit [InnerProductSpace ℝ E] in
@[fun_prop] lemma continuous_ξ : Continuous (ξ (E := E)) :=
  (WithLp.continuous_fst 2 E ℝ).comp continuous_subtype_val
omit [InnerProductSpace ℝ E] in
@[fun_prop] lemma continuous_τ : Continuous (τ (E := E)) :=
  (WithLp.continuous_snd 2 E ℝ).comp continuous_subtype_val

lemma lin_eval (q : Pos E) (u : Directions E) : lin q u = ⟪ξ u,q.1⟫ + τ u * q.2 := by
  simp [lin,WithLp.prod_inner_apply,ξ,τ,mul_comm]

lemma hinge_eval (x : E) (t : ℝ) (u) : hinge (x,t) u = max 0 (⟪ξ u,x⟫ + τ u * t) := by
  rw [hinge,envelope_pair,lin_zero,ContinuousMap.zero_apply,lin_eval]

lemma hinge_nn (x : E) (t : ℝ) (u) : 0 ≤ hinge (x,t) u := by
  rw [hinge_eval]; exact le_max_left _ _

omit [InnerProductSpace ℝ E] in
lemma loss_vanish (x : E) : Tendsto (fun z => stopLoss x (-z)) atTop (𝓝 0) := by
  by_cases e : x = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
    simp [stopLoss,e,max_eq_left (neg_nonpos.mpr hz)]
  have g : Tendsto (fun z : ℝ => -z/‖x‖) atTop atBot :=
    Tendsto.atBot_div_const (norm_pos_iff.mpr e) tendsto_neg_atTop_atBot
  have h := ((Real.tendsto_exp_atBot.comp g).const_add 1).log (by norm_num : (1:ℝ)+0 ≠ 0)
  simpa [stopLoss,e,softplus,Function.comp_def] using h.const_mul ‖x‖

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

structure Anchored (μ : Measure (Directions E)) : Prop where
  mass : (∫ u, τ u ∂μ) = 1
  calls (x : E) (t : ℝ) : (∫ u, hinge (x,t) u ∂μ) = stopLoss x t

theorem support_law (p : Price K E) (hp : Conic p) (hs : s.Nonempty) :
    ∃ μ : Measure (Directions E), IsFiniteMeasure μ ∧ Anchored μ ∧
      (∫ u, envelope hs u ∂μ) = scalar p s := by
  obtain ⟨μ,hμ,e,g⟩ := supporting p hp hs
  refine ⟨μ,hμ,⟨?_,fun x t => (g _ (Zonotope.segment 0 (x,t))).trans (scalar_stop p hp x t)⟩,e⟩
  have q := g _ (Zonotope.point (0,1))
  rw [scalar_point p hp,envelope_one] at q
  simpa [lin_eval] using q

variable {μ : Measure (Directions E)} [IsFiniteMeasure μ]

lemma sphere_int (f : Profile E) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma Anchored.nonneg (h : Anchored μ) : ∀ᵐ u ∂μ, 0 ≤ τ u := by
  have e : (∫ u, hinge (0,-1) u ∂μ) = 0 := by
    rw [h.calls]; norm_num [stopLoss]
  have t := (integral_eq_zero_iff_of_nonneg (hinge_nn 0 (-1)) (sphere_int _)).mp e
  filter_upwards [t] with u hu
  change hinge (0,-1) u = 0 at hu
  simpa [hinge_eval] using hu

lemma Anchored.equator (h : Anchored μ) (x : E) : ∀ᵐ u ∂μ, τ u = 0 → ⟪ξ u,x⟫ ≤ 0 := by
  let f := {u : Directions E | τ u = 0}.indicator (hinge (x,0))
  have hi : Integrable f μ := (sphere_int _).indicator (measurableSet_eq_fun continuous_τ.measurable
    measurable_const)
  have nn (u) : 0 ≤ f u := Set.indicator_nonneg (fun _ _ => hinge_nn _ _ _) u
  have e : (∫ u, f u ∂μ) = 0 := by
    refine le_antisymm (ge_of_tendsto (loss_vanish x) (Eventually.of_forall fun z => ?_))
      (integral_nonneg nn)
    rw [← h.calls]
    refine integral_mono hi (sphere_int _) fun u => ?_
    by_cases hu : τ u = 0
    · simp [f,hu,hinge_eval]
    rw [show f u = 0 by simp [f,hu]]
    exact hinge_nn x (-z) u
  have t := (integral_eq_zero_iff_of_nonneg nn hi).mp e
  filter_upwards [t] with u hu
  intro a
  have g : f u = 0 := hu
  simpa [f,Set.indicator,a,hinge_eval] using g

lemma Anchored.positive (h : Anchored μ) : ∀ᵐ u ∂μ, 0 < τ u := by
  let b := stdOrthonormalBasis ℝ E
  filter_upwards [h.nonneg,ae_all_iff.mpr (fun i => h.equator (b i)),
    ae_all_iff.mpr (fun i => h.equator (-b i))] with u hu hp hm
  refine hu.lt_of_ne fun e => ?_
  have eq (i) : ⟪ξ u,b i⟫ = 0 := by
    have l := hm i e.symm
    rw [inner_neg_right,neg_nonpos] at l
    exact le_antisymm (hp i e.symm) l
  have z : ξ u = 0 := by
    have t := b.sum_inner_mul_inner (ξ u) (ξ u)
    simp [eq] at t
    exact norm_eq_zero.mp (by nlinarith)
  have v : (u : Eu E) = 0 := WithLp.ofLp_injective _ (Prod.ext z e.symm)
  have r : ‖(u : Eu E)‖ = 1 := by simp
  simp [v] at r

end AtgCheck.Scored
