import AtgCheck.FrameAverage
import AtgCheck.FramePrice
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-! Exact orthogonal frames for Corollary 5.9. Rather than orthonormalizing
Gaussian columns after sampling, concatenate n independent orthogonal copies
and normalize by sqrt(n). Every frame is already an isometry. -/
noncomputable section
namespace AtgCheck.Frame
open OAI.NumberTheory.Transcendence Schanuel TensorPrice Cube
open MeasureTheory
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

abbrev Rot (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :=
  unitary (E →L[ℝ] E)
abbrev Blocks (E : Type) (n : ℕ) := PiLp 2 (fun _ : Fin n => E)

instance compactRot : CompactSpace (Rot E) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset isClosed_unitary ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right]
  apply u.opNorm_le_bound zero_le_one
  intro x
  rw [u.norm_map_of_mem_unitary hu, one_mul]

def bundle (u : Fin n → Rot E) (x : E) : Blocks E n :=
  WithLp.toLp 2 (fun i => Unitary.linearIsometryEquiv (u i)⁻¹ x)

lemma bundle_cont (x : E) : Continuous (fun u : Fin n → Rot E => bundle u x) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => E)).comp
  apply continuous_pi
  intro i
  exact (continuous_apply i).inv.subtype_val.clm_apply continuous_const

lemma bundle_scale (u : Fin n → Rot E) (x : E) (t : ℝ) :
    bundle u (t • x) = t • bundle u x := by
  ext i
  simp [bundle]

lemma bundle_dist (u : Fin n → Rot E) (x y : E) :
    dist (bundle u x) (bundle u y) = √(n:ℝ) * dist x y := by
  rw [PiLp.dist_eq_of_L2]
  simp only [bundle, PiLp.toLp_apply, fun i => (Unitary.linearIsometryEquiv (u i)⁻¹).isometry.dist_eq x y, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg]

lemma bundle_moves (u : Fin n → Rot E) (a : Rot E)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (x : E) :
    dist ((∑ i, c i) • bundle u x) ((∑ i, c i • bundle (toggle a {i} * u)) x) ≤
      √(∑ i, c i^2) * (2 * ‖x‖) := by
  let y (i : Fin n) := bundle u x - bundle (toggle a {i} * u) x
  have off (i j : Fin n) (h : i ≠ j) : (y i) j = 0 := by
    simp [y, bundle, toggle, Ne.symm h]
  have bd (j : Fin n) : ‖(y j) j‖ ≤ 2 * ‖x‖ := by
    unfold y
    rw [PiLp.sub_apply]
    exact (norm_sub_le _ _).trans (by simp [bundle, two_mul])
  have ev (j : Fin n) : (∑ i, c i • y i : Blocks E n) j = c j • (y j) j := by
    change (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin n => E) j) _ = _
    rw [map_sum, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [off i j hi]
    · simp
  rw [dist_eq_norm, Finset.sum_apply, Finset.sum_smul, ← Finset.sum_sub_distrib]
  simp only [Pi.smul_apply, ← smul_sub]
  change ‖(∑ i, c i • y i : Blocks E n)‖ ≤ _
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [ev, norm_smul, Real.norm_of_nonneg (hc i), mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bd i) 2) (sq_nonneg _)

def mirror (v : E) : Rot E :=
  Unitary.linearIsometryEquiv.symm (ℝ ∙ v)ᗮ.reflection

lemma mirror_inv (v : E) : mirror v * mirror v = 1 := by
  apply Unitary.linearIsometryEquiv.injective
  rw [map_mul, map_one, mirror, MulEquiv.apply_symm_apply]
  apply LinearIsometryEquiv.ext
  intro x
  exact Submodule.reflection_reflection (ℝ ∙ v)ᗮ x

lemma reflected (v : E) (u : Fin n → Rot E) :
    bundle ((fun _ => mirror v) * u) = bundle u ∘ (ℝ ∙ v)ᗮ.reflection := by
  funext x
  ext i
  simp only [bundle, Function.comp_apply, Pi.mul_apply, mul_inv_rev, PiLp.toLp_apply]
  rw [show (mirror v)⁻¹ = mirror v from inv_eq_of_mul_eq_one_right (mirror_inv v),
    map_mul, mirror, MulEquiv.apply_symm_apply]
  rfl
end AtgCheck.Frame
