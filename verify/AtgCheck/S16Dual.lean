/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI, openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2
OAI/NumberTheory/Transcendence/Arith/Geometry/Transference.lean.
Changes for Lemma 16.3 include the public dual bound and its contrapositive.
See verify/vendor/openai/LICENSE.
-/
import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
import Mathlib.Analysis.RCLike.Extend
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.Dual


/-! Blichfeldt's argument connecting the lengths of primal and dual vectors. -/
noncomputable section
namespace AtgCheck.Transfer

open Real
open Module (Basis finrank)
open scoped Classical


open scoped RealInnerProductSpace


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Blichfeldt

open MeasureTheory ZSpan
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem exists_short (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E)
    {r : ℝ} (hr : 0 < r) (hd : |e.toBasis.det b| < r ^ finrank ℝ E) :
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ≤ r * √(finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hm : MeasurableSet (r • fundamentalDomain e.toBasis) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.measurableSet_image'
      (fundamentalDomain_measurableSet _)
  have (p : Submodule ℤ E) : VAddInvariantMeasure p E μ :=
    inferInstanceAs (VAddInvariantMeasure p.toAddSubgroup E μ)
  have hmeas (p : Submodule ℤ E) : MeasurableVAdd p E :=
    inferInstanceAs (MeasurableVAdd p.toAddSubgroup E)
  have hlt : μ (fundamentalDomain b) < μ (r • fundamentalDomain e.toBasis) := by
    rw [measure_fundamentalDomain b μ e.toBasis, μ.addHaar_smul_of_nonneg hr.le]
    exact (ENNReal.mul_lt_mul_iff_left
      ((ZSpan.isAddFundamentalDomain e.toBasis μ).measure_ne_zero (NeZero.ne μ))
      (fundamentalDomain_isBounded _).measure_lt_top.ne).mpr
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hd)
  obtain ⟨x, y, hxy, h⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (ZSpan.isAddFundamentalDomain b μ) hm.nullMeasurableSet hlt
  obtain ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, _, ⟨t, ht, rfl⟩, he⟩ := Set.not_disjoint_iff.mp h
  refine ⟨_, (x-y).property, fun h => sub_ne_zero.mpr hxy (Subtype.ext h), ?_⟩
  change y.val + r • t = x.val + r • s at he
  rw [show (x-y).val = r • (t-s) by
       rw [Submodule.coe_sub, smul_sub]; linear_combination (norm := abel) -he,
      norm_smul, Real.norm_of_nonneg hr.le]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [le_sqrt (norm_nonneg _) (by positivity), ← e.sum_sq_norm_inner_right]
  rw [Module.finrank_eq_card_basis b]
  apply le_trans (b := ∑ _i : ι, (1 : ℝ)) _ (by simp)
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_one₀ (norm_nonneg _)
  have hs := hs i
  have ht := ht i
  simp only [e.coe_toBasis_repr_apply, e.repr_apply_apply, Set.mem_Ico] at hs ht
  rw [Real.norm_eq_abs, abs_le, inner_sub_right]
  constructor <;> linarith

private theorem dual_basis (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E) :
    ∃ c : Basis ι ℝ E, (∀ i x, ⟪c i, x⟫ = b.repr x i) ∧
      |e.toBasis.det c| * |e.toBasis.det b| = 1 := by
  let D : E ≃ₗ[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toLinearEquiv
  let c := b.dualBasis.map (LinearMap.toContinuousLinearMap.trans D.symm)
  have h (i : ι) (x : E) : ⟪c i, x⟫ = b.repr x i := by
    change D (c i) x = _
    rw [Basis.map_apply, LinearEquiv.trans_apply, D.apply_symm_apply]
    exact b.dualBasis_apply i x
  refine ⟨c, h, ?_⟩
  have hd : (e.toBasis.toMatrix c).transpose * e.toBasis.toMatrix b = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Basis.toMatrix_apply,
      e.coe_toBasis_repr_apply, e.repr_apply_apply, real_inner_comm (c i)]
    rw [e.sum_inner_mul_inner, h]
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [← abs_mul, Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose,
    ← Matrix.det_mul, hd, Matrix.det_one, abs_one]

end Blichfeldt

def IntegralPairing (Γ : Submodule ℤ E) (y : E) : Prop :=
  ∀ z ∈ Γ, ∃ n : ℤ, ⟪y, z⟫ = n

private theorem short_dual [Nontrivial E] (Γ : Submodule ℤ E)
    (hspan : Submodule.span ℝ (Γ : Set E) = ⊤)
    {h : ℝ} (hh : 0 < h) (hΓ : ∀ x ∈ Γ, x ≠ 0 → 2 * finrank ℝ E < ‖x‖ * h) :
    ∃ y, IntegralPairing Γ y ∧ y ≠ 0 ∧ ‖y‖ < h := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have : DiscreteTopology Γ := by
    apply discreteTopology_of_isOpen_singleton_zero
    rw [Metric.isOpen_iff]
    rintro _ rfl
    refine ⟨2 * finrank ℝ E / h, by positivity, fun x hx => Subtype.ext ?_⟩
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hh] at hx
    exact of_not_not (fun h => hx.asymm (hΓ _ x.property h))
  have : IsZLattice ℝ Γ := ⟨hspan⟩
  let b := Module.finBasisOfFinrankEq ℤ Γ (ZLattice.rank ℝ Γ)
  let a := b.ofZLatticeBasis ℝ Γ
  let e := stdOrthonormalBasis ℝ E
  let s := √(finrank ℝ E)
  have hs : 0 < s := by positivity
  have hs' : s ^ 2 = (finrank ℝ E : ℝ) := sq_sqrt hn.le
  have hd : (2*s/h) ^ finrank ℝ E ≤ |e.toBasis.det a| := by
    by_contra! hh'
    obtain ⟨x, hx, hx0, hxn⟩ := exists_short _ _ (by positivity) hh'
    rw [b.ofZLatticeBasis_span ℝ] at hx
    refine (hΓ x hx hx0).not_ge ((mul_le_mul_of_nonneg_right hxn hh.le).trans ?_)
    change 2*s/h*s*h ≤ _
    rw [mul_right_comm, div_mul_cancel₀ _ hh.ne', mul_assoc, ← sq, hs']
  obtain ⟨c, hc, hcd⟩ := dual_basis e a
  have hd' : |e.toBasis.det c| < (3*h/4/s) ^ finrank ℝ E := by
    by_contra! hh'
    have := mul_le_mul hh' hd (by positivity) (abs_nonneg _)
    rw [hcd, ← mul_pow, show 3*h/4/s * (2*s/h) = 3/2 by field_simp;norm_num] at this
    exact (one_lt_pow₀ (by norm_num) Module.finrank_pos.ne').not_ge this
  obtain ⟨y, hy, hy0, hyn⟩ := exists_short _ _ (by positivity) hd'
  refine ⟨y, ?_, hy0, hyn.trans_lt (by rw [div_mul_cancel₀ _ hs.ne']; linarith)⟩
  obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
  suffices ∀ z : Γ, ∃ n : ℤ, ⟪∑ i, m i • c i, (z : E)⟫ = n from
    fun z hz => this ⟨z, hz⟩
  intro z
  use ∑ i, m i * b.repr z i
  rw [sum_inner, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hc,
    b.ofZLatticeBasis_repr_apply ℝ, Int.cast_mul]



theorem short_primal [Nontrivial E] (Γ : Submodule ℤ E)
    (hspan : Submodule.span ℝ (Γ : Set E) = ⊤)
    {h : ℝ} (hh : 0 < h)
    (d : ∀ y, IntegralPairing Γ y → y ≠ 0 → h ≤ ‖y‖) :
    ∃ w ∈ Γ, w ≠ 0 ∧ ‖w‖ * h ≤ 2 * finrank ℝ E := by
  by_contra! hΓ
  obtain ⟨y,hd,hy,hb⟩ := short_dual Γ hspan hh hΓ
  exact hb.not_ge (d y hd hy)

end AtgCheck.Transfer
