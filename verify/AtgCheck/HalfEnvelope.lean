import AtgCheck.HalfBound

/-! Increase C before fixing the number of blocks, leaving the size,
maximum and initial reference load unchanged. -/
noncomputable section
namespace AtgCheck.Halving
open Finset Dose
open scoped BigOperators Classical
variable {A B C D R n x m k N X F z y : ℝ} {r : ℕ}
open Repack
variable {W L I K : Type} [Fintype W] [Fintype L] [Fintype I] [Fintype K]
  {d : ℕ} {w : W → L → Fin d → ℝ} {l : W → L → ℝ}
  {f : I → ℝ} {j : I → K → W × L} {a b : ℝ}

theorem envelope (rep : Estimates n R D x C z l w) (hc : 0≤C) (cb : C≤B)
    (hn : 0≤n) (hx : 0≤x) (hr : 0≤R) : Estimates n R D x B z l w := by
  have h := mul_le_mul_of_nonneg_right cb (mul_nonneg hn hx)
  refine ⟨rep.lower,rep.upper.trans (mul_le_mul_of_nonneg_right cb hn),
    fun v => (rep.first v).trans h,rep.second.trans
    (pow_le_pow_left₀ (by positivity) h 2),rep.peak,rep.width.trans h,?_⟩
  refine le_trans ?_ (rep.tail.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cb hn) (sq_nonneg _)))
  have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cb hr) hx
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  exact pow_le_pow_left₀ (le_max_right ..)
    (max_le_max (sub_le_sub_left u _) le_rfl) 2

theorem calibrated {i t e : ℕ} (hd : (e:ℝ) ≤ Binary.power i)
    (he : (d:ℝ) ≤ Binary.power t) (d₁ : 1 ≤ (d:ℝ))
    (rep : Estimates n R D x (barConstant (Binary.padded e) d) z l w)
    (hn : 0≤n) (hx : 0≤x) (hr : 0≤R) :
    Estimates n R D x (Binary.power (Binary.structural i t)) z l w :=
  envelope rep (le_trans (by norm_num) (uniform _ _).1)
    (Binary.structure_bound i t hd he d₁) hn hx hr

end AtgCheck.Halving
