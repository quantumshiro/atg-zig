import AtgCheck.Flats

/-! A rational certificate for an isometric placement. Coefficients encode
coordinate j in units of sqrt(w j). The checker never needs to evaluate a
square root numerically. -/
namespace AtgCheck.Gram
open OAI.NumberTheory.Transcendence Schanuel TensorPrice
variable {m n r : ℕ}
def squared (x : Matrix (Fin m) (Fin n) ℚ) (w : Fin n → ℚ) (i j : Fin m) : ℚ :=
  ∑ k, w k * (x i k - x j k)^2

noncomputable def place (x : Matrix (Fin m) (Fin n) ℚ) (w : Fin n → ℚ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k => Real.sqrt (w k) * x i k

theorem correct (x : Matrix (Fin m) (Fin n) ℚ) (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j)
    (i j : Fin m) : dist (place x w i) (place x w j) ^ 2 = (squared x w i j : ℝ) := by
  rw [PiLp.dist_sq_eq_of_L2, squared, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h : (0 : ℝ) ≤ w k := by exact_mod_cast hw k
  simp only [place, PiLp.toLp_apply, Real.dist_eq, sq_abs, ← mul_sub,
    mul_pow, Real.sq_sqrt h, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub]

theorem same_price (x : Matrix (Fin m) (Fin n) ℚ) (y : Matrix (Fin m) (Fin r) ℚ)
    (u : Fin n → ℚ) (v : Fin r → ℚ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i j, squared x u i j = squared y v i j) :
    (selectPrice _).pull (place x u) = (selectPrice _).pull (place y v) := by
  apply isometry_invariant
  intro i j
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [correct _ _ hu, correct _ _ hv, h]

end AtgCheck.Gram
