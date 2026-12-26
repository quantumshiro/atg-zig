import AtgCheck.AppPoles
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Project the positive hemisphere by ξ/τ, weighting by τ. All
expectations refer to the same random vector. -/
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

def pay (q : Pos E) (z : E) := ⟪z,q.1⟫ + q.2
def top (hs : s.Nonempty) (z : E) := s.sup' hs (fun q => pay q z)

@[fun_prop] lemma continuous_pay (q : Pos E) : Continuous (pay q) := by unfold pay; fun_prop
@[fun_prop] lemma continuous_top (hs : s.Nonempty) : Continuous (top hs) := by unfold top; fun_prop

def project (u : Directions E) := (τ u)⁻¹ • ξ u

lemma lifted (q : Pos E) {u : Directions E} (h : 0 < τ u) :
    τ u * pay q (project u) = lin q u := by
  rw [lin_eval,pay,project,real_inner_smul_left,mul_add,mul_inv_cancel_left₀ h.ne']

lemma lifted_top (hs : s.Nonempty) {u : Directions E} (h : 0 < τ u) :
    τ u * top hs (project u) = envelope hs u := by
  apply le_antisymm
  · obtain ⟨q,hq,e⟩ := exists_mem_eq_sup' hs (fun q => pay q (project u))
    rw [top,e,lifted q h]
    exact vertex_le _ hq _
  obtain ⟨q,hq,e⟩ := peak hs u
  rw [e,← lifted q h]
  exact mul_le_mul_of_nonneg_left (le_sup' (fun q => pay q (project u)) hq) h.le

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def distribution (μ : Measure (Directions E)) : Measure E :=
  (μ.withDensity (fun u => ENNReal.ofReal (τ u))).map project

@[fun_prop] lemma project_meas : Measurable (project (E := E)) :=
  continuous_τ.measurable.inv.smul continuous_ξ.measurable

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma tau_meas : Measurable (fun u : Directions E => ENNReal.ofReal (τ u)) :=
  continuous_τ.measurable.ennreal_ofReal

variable {μ : Measure (Directions E)} [IsFiniteMeasure μ]

lemma Anchored.probability (h : Anchored μ) : IsProbabilityMeasure (distribution μ) := by
  constructor
  have hi : Integrable τ μ :=
    continuous_τ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [distribution,Measure.map_apply project_meas MeasurableSet.univ,Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi h.nonneg,h.mass,ENNReal.ofReal_one]

lemma Anchored.moment (h : Anchored μ) : Integrable (fun z => z) (distribution μ) := by
  rw [distribution,integrable_map_measure (by fun_prop) project_meas.aemeasurable,
    integrable_withDensity_iff_integrable_smul' tau_meas (by simp)]
  have hi : Integrable ξ μ := continuous_ξ.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine (integrable_congr ?_).mpr hi
  filter_upwards [h.positive] with u hu
  simp [project,ENNReal.toReal_ofReal hu.le,smul_inv_smul₀ hu.ne']

lemma Anchored.push (h : Anchored μ) {f : E → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂distribution μ) = ∫ u, τ u * f (project u) ∂μ := by
  rw [distribution,integral_map project_meas.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul tau_meas (by simp)]
  apply integral_congr_ae
  filter_upwards [h.positive] with u hu
  simp [ENNReal.toReal_ofReal hu.le]

lemma Anchored.expectation (h : Anchored μ) (hs : s.Nonempty) :
    (∫ z, top hs z ∂distribution μ) = ∫ u, envelope hs u ∂μ := by
  rw [h.push (continuous_top hs)]
  exact integral_congr_ae (h.positive.mono (fun _ hu => lifted_top hs hu))

lemma Anchored.stop (h : Anchored μ) (x : E) (t : ℝ) :
    (∫ z, max 0 (⟪z,x⟫ + t) ∂distribution μ) = stopLoss x t := by
  rw [h.push (by fun_prop),← h.calls]
  apply integral_congr_ae
  filter_upwards [h.positive] with u hu
  rw [mul_max_of_nonneg _ _ hu.le,mul_zero,hinge,envelope_pair,
    lin_zero,ContinuousMap.zero_apply]
  exact congrArg (max 0) (lifted (x,t) hu)

end AtgCheck.Scored
