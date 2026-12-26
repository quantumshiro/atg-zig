import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace AtgCheck
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An isometric change of coordinates realizes every finite-dimensional space. -/
theorem finite_inner_flat
    (planes : ∀ d : ℕ, ∃ p : Price ℚ (EuclideanSpace ℝ (Fin d)), p.d = dist)
    [FiniteDimensional ℝ E] : ∃ p : Price ℚ E, p.d = dist := by
  let f := (stdOrthonormalBasis ℝ E).repr
  obtain ⟨p, hp⟩ := planes (Module.finrank ℝ E)
  refine ⟨p.pull f, ?_⟩
  funext x y
  rw [Price.d_pull, hp, f.isometry.dist_eq]

/-- The finite intersection property extends wire distances simultaneously
to an arbitrary real inner product space, without a separability assumption. -/
theorem inner_flat [Laws]
    (planes : ∀ d : ℕ, ∃ p : Price ℚ (EuclideanSpace ℝ (Fin d)), p.d = dist) :
    ∃ p : Price ℚ E, p.d = dist := by
  let t : E × E → Set (Price ℚ E) := fun i => {p | p.d i.1 i.2 = dist i.1 i.2}
  have closed : ∀ i, IsClosed (t i) :=
    fun i => isClosed_eq (Price.continuous_d _ _) continuous_const
  have h := (Laws.compact (K := ℚ) (dist : E → E → ℝ)).inter_iInter_nonempty t closed
  suffices (∀ u : Finset (E × E),
    ({p : Price ℚ E | ∀ a b, p.d a b ≤ dist a b} ∩ ⋂ i ∈ u, t i).Nonempty) by
    obtain ⟨p, _, hp⟩ := h this
    exact ⟨p, funext fun a => funext fun b => Set.mem_iInter.mp hp (a,b)⟩
  intro u
  let M := Submodule.span ℝ ((u.image fun i => i.1 - i.2 : Finset E) : Set E)
  have : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
  obtain ⟨p, hp⟩ := finite_inner_flat (E:=M) planes
  refine ⟨p.pull M.orthogonalProjectionOnto, ?_, ?_⟩
  · intro a b
    rw [Price.d_pull, hp, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact M.norm_orthogonalProjectionOnto_apply_le _
  · apply Set.mem_iInter₂.mpr
    intro i hi
    change (p.pull _).d i.1 i.2 = dist i.1 i.2
    rw [Price.d_pull, hp, dist_eq_norm, dist_eq_norm, ← map_sub]
    apply M.norm_orthogonalProjectionOnto_apply
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
end AtgCheck
