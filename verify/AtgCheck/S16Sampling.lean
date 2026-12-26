import AtgCheck.S16Density

/-! Greedy node selection with an explicit separation scale. -/
noncomputable section
namespace AtgCheck.Transfer.Interpolation
open Finset Polynomial
open scoped Classical
variable {n D : ℕ} {R δ : ℝ}
open MeasureTheory
open scoped ENNReal


variable {a C : ℝ}

/-- A uniform bound on small balls. For normalized planar Lebesgue
measure on a disk of radius r we can take max 1 (1/r²). -/
def SmallBalls (μ : Measure ℂ) (C : ℝ) := ∀ z : ℂ, ∀ t : ℝ, 0 < t → t ≤ 1 →
  μ.real (Metric.ball z t) ≤ C*t

theorem select {μ : Measure ℂ} [IsProbabilityMeasure μ] {E : Set ℂ}
    (hc : 1 ≤ C) (balls : SmallBalls μ C) (hd : 0 < δ) (hu : δ ≤ 1)
    (k : ℕ) (h : k*(C*δ) ≤ μ.real E) :
    ∃ x : Fin k → ℂ, (∀ i, x i ∈ E) ∧ ∀ i j, i ≠ j → δ ≤ ‖x i - x j‖ := by
  have hp : 0 < C*δ := mul_pos (by linarith) hd
  induction k with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    have le : (k:ℝ)*(C*δ) < μ.real E := by push_cast at h; nlinarith
    obtain ⟨x,hx,hsep⟩ := ih le.le
    obtain ⟨z,hz,far⟩ : ∃ z ∈ E, z ∉ ⋃ j, Metric.ball (x j) δ := by
      by_contra! h'
      have bound := (measureReal_mono (μ:=μ) (show E ⊆ ⋃ j, Metric.ball (x j) δ from fun z hz =>
        h' z hz)).trans (measureReal_iUnion_fintype_le _)
      apply le.not_ge
      exact bound.trans ((Finset.sum_le_sum (fun i _ => balls (x i) δ hd hu)).trans
        (by simp))
    have sep (j) : δ ≤ ‖z-x j‖ := by
      rw [← dist_eq_norm_sub]
      exact le_of_not_gt (fun hl => far (Set.mem_iUnion.mpr ⟨j,Metric.mem_ball.mpr hl⟩))
    refine ⟨Fin.cons z x,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hz
      | succ i => simpa using hx i
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · simpa using sep _
    · rw [norm_sub_rev];simpa using sep _
    · simp at ne
      simpa using hsep _ _ ne

end AtgCheck.Transfer.Interpolation
