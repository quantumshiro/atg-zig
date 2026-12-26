import AtgCheck.Frobenius
import AtgCheck.Minor
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp

/-! Theorem 2.1 on a matrix with a decomposition into disjoint identity blocks. -/
namespace AtgCheck
open OAI.NumberTheory.Transcendence.Tensor.Robust
open scoped Matrix Matrix.Norms.Frobenius
open Matrix

theorem norm_lower (d : ℂ) (a : ℤ) (hd : DivBy d a) (hne : d ≠ 0) :
    (2:ℝ)^a ≤ ‖d‖ := by
  obtain ⟨n, rfl⟩ := hd
  have hn : n ≠ 0 := by rintro rfl; simp at hne
  have habs : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast (show 1 ≤ |n| from abs_pos.mpr hn)
  rw [norm_mul, norm_zpow, Complex.norm_intCast, Complex.norm_ofNat]
  exact le_mul_of_one_le_right (by positivity) habs

theorem log_comparison (q b s R : ℕ) (u : ℝ)
    (h : (2:ℝ)^((q:ℤ)*s - ((q:ℤ)+b)*R) ≤ u^s) :
    (s:ℝ) * (q - Real.logb 2 u) ≤ (q + (b:ℝ)) * R := by
  have hi := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow] at hi
  push_cast at hi
  linarith

theorem scale_bound (ε r s : ℝ) (he : 0 ≤ ε) (hlt : ε < 1) 
    (hs : (1 - ε^2) * r ≤ s) :
    ε * √r ≤ √s * (ε / √(1 - ε^2)) := by
  have hpos : 0 < 1 - ε^2 := by nlinarith
  have hh := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul hpos.le] at hh
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hh he]


variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The estimate on one identity block. The rank in the conclusion is the
rank of Z, even when the correcting matrix G has full rank. -/
theorem block_rank_bound (Z G : Matrix ι ι ℂ) (q b : ℕ) (hq : 0 < q)
    (hz : ∀ i j, DivBy (Z i j) (-(b:ℤ))) (hg : ∀ i j, DivBy (G i j) q)
    (ε : ℝ) (he : 0 ≤ ε) (hlt : ε < 1)
    (herr : ‖1 - (Z+G)‖^2 ≤ ε^2 * Fintype.card ι) :
    (1 - ε^2) * Fintype.card ι * (q - Real.logb 2 (1 + ε / √(1 - ε^2))) /
      (q + (b:ℝ)) ≤ Z.rank := by
  let B := Z + G
  let u := 1 + ε / √(1 - ε^2)
  have h0 : 0 < 1 - ε^2 := by nlinarith
  have hs : (1 - ε^2) * Fintype.card ι ≤ (B.rank:ℝ) := by
    have h := rank_perturbation B
    change ‖1 - B‖^2 ≤ _ at herr
    linarith
  have hp : 0 < B.rank := by
    exact_mod_cast (show (0:ℝ) < B.rank from lt_of_lt_of_le (by positivity) hs)
  let _ : Nonempty (Fin B.rank) := Fin.pos_iff_nonempty.mp hp
  obtain ⟨rows, cols, hdet⟩ := exists_minor B
  have hm : ‖B.submatrix rows cols‖ ≤ √(Fintype.card (Fin B.rank)) * u := by
    have hE : ‖1 - B‖ ≤ ε * √(Fintype.card ι) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact herr
    have heq : B.submatrix rows cols =
        (1 : Matrix ι ι ℂ).submatrix rows cols - (1 - B).submatrix rows cols := by
      ext i j; simp [Matrix.submatrix_apply]
    rw [heq]
    apply (norm_sub_le _ _).trans
    dsimp [u]
    rw [mul_add, mul_one]
    apply add_le_add (identity_submatrix_norm rows cols)
    rw [Fintype.card_fin]
    exact (submatrix_norm _ _ _).trans (hE.trans (scale_bound _ _ _ he hlt hs))
  have hdiv : DivBy (B.submatrix rows cols).det
      ((q:ℤ)*Fintype.card (Fin B.rank) - ((q:ℤ)+b)*Z.rank) :=
    minor_divisibility (Z.submatrix rows cols) (G.submatrix rows cols) q b Z.rank
      (Z.rank_submatrix_le _ _) (fun i j => hz _ _) (fun i j => hg _ _)
  have ht := (norm_lower _ _ hdiv hdet).trans (det_norm_le _ u (by unfold u; positivity) hm)
  rw [Fintype.card_fin] at ht
  rw [div_le_iff₀ (by positivity), mul_comm (Z.rank:ℝ)]
  by_cases hsign : 0 ≤ q - Real.logb 2 u
  · exact (mul_le_mul_of_nonneg_right hs hsign).trans (log_comparison _ _ _ _ u ht)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hsign))
      (by positivity)

end AtgCheck
