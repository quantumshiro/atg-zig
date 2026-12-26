/-
SPDX-License-Identifier: Apache-2.0
The one-dimensional rounding step adapts the project lemma in
OpenAI, openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/Transcendence/Arith/Geometry/Transference.lean.
This version retains the initial dual minimum through every projection.
See verify/vendor/openai/LICENSE.
-/
import AtgCheck.S16Dual

/-! A Euclidean covering theorem for lattices with long dual vectors.
The scale is sharp enough to keep the stated discriminant threshold
in Lemma 16.3. We never require Banaszczyk's stronger estimate. -/
noncomputable section
namespace AtgCheck.Transfer
open Real Module Submodule
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} {h : ℝ} {x : E}

omit [FiniteDimensional ℝ E] in
private theorem combine (hh : 0 < h) {w : E} (hw : w ≠ 0)
    (ho : ‖(ℝ ∙ w)ᗮ.orthogonalProjectionOnto x‖^2 * h^2 ≤ (n:ℝ)^3)
    (hi : |⟪w, x⟫| * h ≤ (n+1) * ‖w‖) :
    ‖x‖^2 * h^2 ≤ (↑(n+1 : ℕ):ℝ)^3 := by
  have hpos := norm_pos_iff.mpr hw
  have hl : ‖(ℝ ∙ w).orthogonalProjectionOnto x‖ * h ≤ n + 1 := by
    change ‖(ℝ ∙ w).starProjection x‖ * h ≤ _
    rw [starProjection_singleton, RCLike.ofReal_real_eq_id, norm_smul,
      Real.norm_eq_abs, abs_div, id_eq, abs_of_pos (sq_pos_of_pos hpos)]
    field_simp
    rwa [mul_comm ‖w‖]
  rw [norm_sq_eq_add_norm_sq_projection x (ℝ ∙ w), add_mul, ← mul_pow]
  refine (add_le_add (pow_le_pow_left₀ (by positivity) hl _) ho).trans ?_
  push_cast
  nlinarith


theorem euclidean (hh : 0 < h) (hn : finrank ℝ E = n)
    (Γ : Submodule ℤ E) (sp : span ℝ (Γ : Set E) = ⊤)
    (d : ∀ y, IntegralPairing Γ y → y ≠ 0 → h ≤ ‖y‖) (x : E) :
    ∃ z ∈ Γ, ‖x-z‖^2 * h^2 ≤ (n:ℝ)^3 := by
  induction n generalizing E with
  | zero =>
    have := Module.finrank_zero_iff.mp hn
    exact ⟨0,Γ.zero_mem, by rw [Subsingleton.elim x 0]; simp⟩
  | succ n ih =>
    have : Nontrivial E := (not_subsingleton_iff_nontrivial.mp fun he =>
      (Nat.succ_ne_zero n) (hn.symm.trans (Module.finrank_zero_iff.mpr he)))
    have : Fact (finrank ℝ E = n+1) := ⟨hn⟩
    obtain ⟨w,hwΓ,hw,hwh⟩ := short_primal Γ sp hh d
    rw [hn,Nat.cast_add,Nat.cast_one] at hwh
    have hpos := norm_pos_iff.mpr hw
    let W := (ℝ ∙ w)ᗮ
    let P := W.orthogonalProjectionOnto
    let Λ := Γ.map (P.toLinearMap.restrictScalars ℤ)
    have hsp : span ℝ (Λ : Set W) = ⊤ := by
      change span ℝ (P.toLinearMap '' (Γ : Set E)) = ⊤
      rw [Submodule.span_image,sp,Submodule.map_top,LinearMap.range_eq_top]
      exact fun z => ⟨z.val,orthogonalProjectionOnto_mem_subspace_eq_self z⟩
    have hd : ∀ u, IntegralPairing Λ u → u ≠ 0 → h ≤ ‖u‖ := by
      intro u hu ne
      apply d u.val _ (fun he => ne (Subtype.ext he))
      intro z hz
      rw [← inner_orthogonalProjectionOnto_eq_of_mem_left]
      exact hu _ ⟨_, hz, rfl⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hb⟩ := ih (finrank_orthogonal_span_singleton hw) Λ hsp hd (P x)
    change ‖P x - P z‖^2 * _ ≤ _ at hb
    let r := ⟪w, x-z⟫ / ‖w‖^2
    refine ⟨_, Γ.add_mem hz (Γ.smul_mem (round r) hwΓ), combine hh hw ?_ ?_⟩
    · rwa [map_sub, map_add, map_zsmul,
        orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
    · have hr : r * ‖w‖^2 = ⟪w, x-z⟫ := div_mul_cancel₀ _ (by positivity)
      rw [← sub_sub, inner_sub_right, ← hr, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
      calc
        _ = |r - (round r : ℝ)| * (‖w‖ * h) * ‖w‖ := by ring
        _ ≤ 1/2 * (2 * (n+1)) * ‖w‖ := by gcongr; exact abs_sub_round r
        _ = _ := by ring

theorem unit_ball (hn : finrank ℝ E = n) (hn' : 0 < n)
    (Γ : Submodule ℤ E) (sp : span ℝ (Γ : Set E) = ⊤)
    (d : ∀ y, IntegralPairing Γ y → y ≠ 0 → (n:ℝ)^3 ≤ ‖y‖^2) (x : E) :
    ∃ z ∈ Γ, ‖x-z‖ ≤ 1 := by
  have h : (0:ℝ) < (n:ℝ)^3 := by positivity
  obtain ⟨z,hz,b⟩ := euclidean (Real.sqrt_pos_of_pos h) hn Γ sp
    (fun y hy ne => Real.sqrt_le_iff.mpr ⟨norm_nonneg _,d y hy ne⟩) x
  rw [Real.sq_sqrt h.le] at b
  have q := (mul_le_mul_iff_of_pos_right h).mp (b.trans_eq (one_mul _).symm)
  exact ⟨z,hz,by nlinarith⟩
end AtgCheck.Transfer
