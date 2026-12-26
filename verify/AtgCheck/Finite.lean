import OAI.NumberTheory.Transcendence.Tensor.Robust.Table
import OAI.NumberTheory.Transcendence.Arith.Place.Defs
import Mathlib.Tactic.Linarith

/-! Arithmetic obligations that do not require a choice of spectral functional. -/
namespace AtgCheck
open OAI.NumberTheory.Transcendence
open Tensor.Robust

theorem dyadic_mul (a b d e : ℤ) :
    ((2:ℂ)^d * a) * (2^e * b) = 2^(d+e) * ((a*b:ℤ):ℂ) := by
  rw [zpow_add₀ (by norm_num : (2:ℂ) ≠ 0), Int.cast_mul]
  ring

theorem rail_recovery {A : Type} [AddCommGroup A] (I Z H F C G L G' L' : A)
    (branch : Z = I + F) (first : Z - H = C + G + L) (second : F - H = G' + L') :
    I = C + (G - G') + (L - L') := by
  calc
    I = (Z - H) - (F - H) := by rw [branch]; abel
    _ = C + (G - G') + (L - L') := by rw [first, second]; abel

theorem rail_divisibility (G G' : ℂ) (E : ℕ)
    (h : DivBy G (100 * (E:ℤ))) (h' : DivBy G' (20 * (E:ℤ))) :
    DivBy (G-G') (20 * (E:ℤ)) := by
  rw [sub_eq_add_neg]
  exact (h.mono (by omega)).add h'.neg

theorem rail_accuracy (L L' : ℂ) (E : ℕ) (hE : 1 ≤ E)
    (h : ‖L‖ ≤ ((2:ℝ)^(100*E))⁻¹) (h' : ‖L'‖ ≤ ((2:ℝ)^(19*E))⁻¹) :
    ‖L-L'‖ ≤ ((2:ℝ)^(18*E))⁻¹ := by
  have hpow : ∀ b : ℕ, 1+18*E ≤ b → ((2:ℝ)^b)⁻¹ ≤ (2 * 2^(18*E))⁻¹ := by
    intro b hb
    rw [← pow_succ']
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply (norm_sub_le _ _).trans
  apply (add_le_add (h.trans (hpow _ (by omega))) (h'.trans (hpow _ (by omega)))).trans
  rw [mul_inv_rev]
  linarith

theorem place_weight {K : Type} [Field K] [NumberField K] (v : Arith.FinPlace K) :
    v.place.weight = (v.e:ℝ) * v.f / Module.finrank ℚ K := by
  simp [Arith.Place.weight, Arith.FinPlace.deg]

/-- The split with t larger fields is within k/4 of the continuous optimum. -/
theorem split_energy (b k t : ℝ) :
    k * ((k-t)*b^2 + t*(b+1)^2) ≤ (k*b+t)^2 + k^2/4 := by
  nlinarith [sq_nonneg (k/2 - t)]

set_option maxHeartbeats 1000000 in
/-- Equation (10.1) for one Euclidean coordinate. The weights below are
the eight supply masses multiplied by J = 31/16. -/
theorem six_point (A B C D M N : ℝ) :
    (A-B)^2/3 + (C-D)^2 ≤
      (A-C)^2/2 + (A-M)^2/4 + 5*(C-M)^2/6 + (D-N)^2 +
      (B-C)^2/2 + (B-N)^2/4 + 5*(C-N)^2/6 + (D-M)^2 := by
  rw [← sub_nonneg]
  have id :
      (A-C)^2/2 + (A-M)^2/4 + 5*(C-M)^2/6 + (D-N)^2 +
      (B-C)^2/2 + (B-N)^2/4 + 5*(C-N)^2/6 + (D-M)^2 - ((A-B)^2/3 + (C-D)^2) =
      25/12*(M-3/25*A-2/5*C-12/25*D)^2 + 25/12*(N-3/25*B-2/5*C-12/25*D)^2 +
      29/75*(A+25/29*B-45/29*C-9/29*D)^2 + 72/725*(B-5/6*C-1/6*D)^2 := by ring
  rw [id]
  positivity

theorem half_energy (x y : ℚ) : 2 * min x y ≤ x + y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- Scalar hinge in (12.1), including both crossings of the threshold. -/
theorem hinge_divergence (x y M : ℝ) :
    (max 0 (y-M) - max 0 (x-M))^2 ≤
      (max 0 (y-M))^2 - (max 0 (x-M))^2 - 2 * max 0 (x-M) * (y-x) := by
  rcases le_total x M with h | h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    simp
  rw [max_eq_right (sub_nonneg.mpr h)]
  rcases le_total y M with g | g
  · rw [max_eq_left (sub_nonpos.mpr g)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]
  rw [max_eq_right (sub_nonneg.mpr g)]
  exact le_of_eq (by ring)

end AtgCheck
