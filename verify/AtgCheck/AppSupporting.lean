import AtgCheck.AppMajorCost
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! A positive supporting functional exact at the chosen configuration
and at every zonotope. Riesz representation supplies a finite measure. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

open scoped RealInnerProductSpace
open MeasureTheory
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] (p : Price K E)

lemma major_zero (hp : Conic p) : majorCost p 0 = 0 := by
  simpa [scalar_point p hp] using major_support p hp (single 0)

lemma major_line (hp : Conic p) (f : Profile E) (c : ℝ) :
    c * majorCost p f ≤ majorCost p (c • f) := by
  rcases lt_trichotomy 0 c with h|h|h
  · exact (major_scale p hp _ h _).ge
  · subst c; simp [major_zero p hp]
  have t := major_subadd p hp (c • f) (-c • f)
  rw [major_scale p hp _ (neg_pos.mpr h),neg_smul,add_neg_cancel,major_zero p hp] at t
  linarith only [t]

lemma support_map (hp : Conic p) (f : Profile E) :
    ∃ L : Profile E →ₚ[ℝ] ℝ, L f = majorCost p f ∧ ∀ g, L g ≤ majorCost p g := by
  have e (c : ℝ) (h : c • f = 0) : (RingHom.id ℝ) c • majorCost p f = 0 := by
    rcases smul_eq_zero.mp h with hc|hf
    · simp [hc]
    simp [hf,major_zero p hp]
  let m : Profile E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' f (majorCost p f) e
  have h : ∀ g : m.domain, m g ≤ majorCost p g := by
    rintro ⟨g,hg⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hg
    rw [show m ⟨c • f,hg⟩ = c * majorCost p f from LinearPMap.mkSpanSingleton'_apply ..]
    exact major_line p hp f c
  obtain ⟨L,g,t⟩ := exists_extension_of_le_sublinear m (majorCost p)
    (major_scale p hp) (major_subadd p hp) h
  have mono : Monotone L := by
    intro a b hab
    rw [← sub_nonpos,← map_sub]
    exact (t _).trans (major_nonpos p hp (sub_nonpos.mpr hab))
  refine ⟨{ toLinearMap := L, monotone' := mono },?_,t⟩
  exact (g ⟨f,Submodule.mem_span_singleton_self _⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self ..)

variable [MeasurableSpace E] [BorelSpace E]

open scoped CompactlySupported

lemma represent (L : Profile E →ₚ[ℝ] ℝ) :
    ∃ μ : Measure (Directions E), IsFiniteMeasure μ ∧ ∀ f : Profile E, ∫ u, f u ∂μ = L f := by
  let P : C_c(Directions E, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f g => L.map_add _ _
      map_smul' := fun c f => L.map_smul _ _
      monotone' := fun _ _ h => L.monotone h }
  refine ⟨RealRMK.rieszMeasure P,inferInstance,fun f => ?_⟩
  let g : C_c(Directions E, ℝ) := ⟨f,HasCompactSupport.of_compactSpace _⟩
  exact RealRMK.integral_rieszMeasure P g

theorem supporting (hp : Conic p) (hs : s.Nonempty) :
    ∃ μ : Measure (Directions E), IsFiniteMeasure μ ∧
      (∫ u, envelope hs u ∂μ) = scalar p s ∧
      ∀ t : Finset (Pos E), ∀ ht : Zonotope t, (∫ u, envelope ht.ne u ∂μ) = scalar p t := by
  obtain ⟨L,hL,le⟩ := support_map p hp (envelope hs)
  obtain ⟨μ,f,h⟩ := represent L
  refine ⟨μ,f,(h _).trans (hL.trans (major_support p hp hs)),fun t ht => ?_⟩
  rw [h]
  refine le_antisymm ((le _).trans_eq (major_support p hp ht.ne)) ?_
  have g := (le _).trans (major_neg p hp ht)
  rwa [map_neg,neg_le_neg_iff] at g

end AtgCheck.Scored
