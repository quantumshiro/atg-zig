import AtgCheck.S16Hierarchical
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The factors of the normalized measure on a complex polydisc. -/
noncomputable section
namespace AtgCheck.Transfer.Interpolation
open Finset Polynomial
open scoped Classical
variable {n D : ℕ} {R δ : ℝ}
open MeasureTheory
open scoped ENNReal

open ProbabilityTheory

def disk (c : ℂ) (r : ℝ) := ProbabilityTheory.cond volume (Metric.closedBall c r)

theorem normalized {c : ℂ} {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (disk c r) :=
  cond_isProbabilityMeasure_of_finite (Metric.measure_closedBall_pos volume c hr).ne'
    (by rw [Complex.volume_closedBall];finiteness)

theorem disk_bound {c : ℂ} {r : ℝ} (hr : 0 < r) :
    SmallBalls (disk c r) ((r^2)⁻¹) := by
  intro z t ht hu
  rw [disk,measureReal_def,ProbabilityTheory.cond_apply measurableSet_closedBall,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  have b := ENNReal.toReal_mono (by rw [Complex.volume_ball];finiteness)
    (measure_mono (μ:=volume) (Set.inter_subset_right (s:=Metric.closedBall c r) (t:=Metric.ball z t)))
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
  rw [Complex.volume_ball,Complex.volume_closedBall]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow, ENNReal.toReal_ofReal ht.le,
    ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
  have hp := Real.pi_pos
  field_simp
  nlinarith

structure Polydisc (n : ℕ) where
  c : Fin n → ℂ
  r : Fin n → ℝ
  pos : ∀ i, 0 < r i

namespace Polydisc

variable (p : Polydisc n)

def contains (x : Domain n) := ∀ i, x i ∈ Metric.closedBall (p.c i) (p.r i)

def axis (i : Fin n) := disk (p.c i) (p.r i)

instance (i : Fin n) : IsProbabilityMeasure (p.axis i) :=
  normalized (p.pos i)

def measure := Measure.pi p.axis

instance : IsProbabilityMeasure p.measure := by unfold measure;infer_instance

def radius := ∑ i, (‖p.c i‖ + p.r i)

def coefficient := 1 + ∑ i, ((p.r i)^2)⁻¹

theorem radius_pos : 0 ≤ p.radius := Finset.sum_nonneg fun i _ =>
  add_nonneg (norm_nonneg _) (p.pos i).le

theorem coefficient_pos : 1 ≤ p.coefficient := le_add_of_nonneg_right
  (Finset.sum_nonneg fun _ _ => by positivity)

theorem control (i) : SmallBalls (p.axis i) p.coefficient := by
  intro z t ht hu
  apply (disk_bound (c:=p.c i) (p.pos i) z t ht hu).trans
  apply mul_le_mul_of_nonneg_right _ ht.le
  exact (Finset.single_le_sum (f:=fun j => ((p.r j)^2)⁻¹)
    (fun _ _ => by positivity) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

theorem bound (x : Domain n) (hx : p.contains x) (i) : ‖x i‖ ≤ p.radius := by
  have le : ‖x i‖ - ‖p.c i‖ ≤ p.r i := (norm_sub_norm_le (x i) (p.c i)).trans (by
    rw [← dist_eq_norm_sub]
    exact Metric.mem_closedBall.mp (hx i))
  apply le_trans (by linarith : ‖x i‖ ≤ ‖p.c i‖ + p.r i)
  exact Finset.single_le_sum (f:=fun j => ‖p.c j‖ + p.r j)
    (fun j _ => add_nonneg (norm_nonneg _) (p.pos j).le) (Finset.mem_univ i)

end Polydisc
end AtgCheck.Transfer.Interpolation
