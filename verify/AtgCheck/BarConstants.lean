import AtgCheck.BarMoment
import AtgCheck.Loopless

/-! One structural constant for all five estimates in (10.7).
It depends on the two degrees and is independent of R, D and X. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Dose
open scoped BigOperators Classical
variable {W L : Type} [Fintype W] [Fintype L] {R x D n K : ℝ} {y : W → L → ℝ}

def barConstant (K d : ℕ) : ℝ :=
  2+32*K + 6*K*(4+Real.sqrt (8+64*K)+Real.sqrt (d*(8+64*K)))

theorem uniform (K d : ℕ) :
    2≤barConstant K d ∧ 32*K ≤ barConstant K d ∧ 6*K ≤ barConstant K d ∧
    4*(6*K) ≤ barConstant K d ∧ Real.sqrt (8+64*K)*(6*K) ≤ barConstant K d ∧
    Real.sqrt (d*(8+64*K))*(6*K) ≤ barConstant K d := by
  have a : 0≤6*(K:ℝ)*Real.sqrt (8+64*K) := by positivity
  have b : 0≤6*(K:ℝ)*Real.sqrt (d*(8+64*K)) := by positivity
  unfold barConstant
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith [Nat.cast_nonneg (α:=ℝ) K]

variable {k d : ℕ}

lemma tail_enlarge (hr : 0≤R) (hx : 0≤x) (hn : 0≤n)
    (t : (∑ w, ∑ l, excess (y w l) (2*(R*x))^2) ≤ 32*k*n*(D*x)^2) :
    (∑ w, ∑ l, excess (y w l) (barConstant k d * R * x)^2) ≤
      barConstant k d*n*(D*x)^2 := by
  have h := uniform k d
  refine le_trans ?_ (t.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.2.1 hn) (sq_nonneg _)))
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  unfold excess
  apply pow_le_pow_left₀ (le_max_right ..) _ 2
  have e := mul_le_mul_of_nonneg_right h.1 (mul_nonneg hr hx)
  exact max_le_max (by linarith) le_rfl

lemma rescale {B M : ℝ} (hx : 0≤x)
    (hb : 0≤B) (p : n*R≤6*K*M) {c : ℝ} (hc : B*(6*K) ≤ c) (hm : 0≤M) :
    n*(B*R*x) ≤ c*(M*x) := by
  linarith only [mul_le_mul_of_nonneg_right p (show 0≤B*x by positivity),
    mul_le_mul_of_nonneg_right hc (show 0≤M*x by positivity)]

end AtgCheck.Repack
