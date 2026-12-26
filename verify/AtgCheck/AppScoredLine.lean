import AtgCheck.AppScoredEnvelope

/-! Exact logistic integration of certified piecewise linear roofs.
The numerically stable form uses the ordinate at zero and only
negative arguments of exp. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

namespace Envelope
open MeasureTheory

def premium : Line → List Line → ℝ
  | _, [] => 0
  | a, b::u => (b.m - a.m) * softplus (-|cross a b|) + premium b u

def value (a : Line) (u : List Line) := roof a u 0 + premium a u

lemma stable (t : ℝ) : softplus t = max 0 t + softplus (-|t|) := by
  rcases le_total t 0 with h|h
  · rw [abs_of_nonpos h,neg_neg,max_eq_left h,zero_add]
  rw [abs_of_nonneg h,max_eq_right h,softplus,softplus]
  have e : 1 + Real.exp t = Real.exp t * (1 + Real.exp (-t)) := by
    rw [mul_add,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one,add_comm]
  rw [e,Real.log_mul (by positivity) (by positivity),Real.log_exp]

variable {p : Price K ℝ} {ν : Measure ℝ}

lemma affine (hp : Conic p) (g : Logistic ν) (a : Line) :
    (∫ z, a.atZ z ∂ν) = a.t := by
  have t := (scalar_formula p hp g (single (a.m,a.t))).symm.trans (scalar_point _ hp _)
  simpa [Line.atZ,pay,Real.inner_apply,mul_comm] using t

lemma corner (hp : Conic p) (g : Logistic ν) (x : ℝ) :
    (∫ z, max 0 (x-z) ∂ν) = softplus x := by
  have t := (scalar_formula p hp g (insert_nonempty (0 : Pos ℝ) {(-1,x)})).symm.trans
    (scalar_unit _ hp.dist_eq (by simp) _)
  simpa [pay,Real.inner_apply,sub_eq_add_neg,add_comm] using t

theorem integral (hp : Conic p) (g : Logistic ν) {a : Line} {u : List Line} (h : valid a u) :
    Integrable (roof a u) ν ∧ (∫ z, roof a u z ∂ν) = value a u := by
  let := g.prob
  induction u generalizing a with
  | nil =>
    have e : roof a [] = a.atZ := funext fun _ => rfl
    rw [value,e,premium,add_zero]
    refine ⟨(g.moment.const_mul a.m).add (integrable_const a.t),?_⟩
    simpa [Line.atZ] using affine hp g a
  | cons b u ih =>
    obtain ⟨i,t⟩ := ih h.2.2
    have c : Integrable (fun z => max 0 (cross a b - z)) ν :=
      (integrable_const _).sup ((integrable_const _).sub g.moment)
    rw [value,funext (hinge h),premium]
    refine ⟨i.add (c.const_mul _),?_⟩
    rw [integral_add i (c.const_mul _),integral_const_mul,t,corner hp g,stable (cross a b)]
    simp only [value,sub_zero]
    ring

end Envelope
end AtgCheck.Scored
