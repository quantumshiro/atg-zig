import AtgCheck.S16Minkowski
import AtgCheck.S16Different

/-! The dual of a scaled fractional ideal is represented by the
trace pairing. Apply the lattice estimate after identifying every
short dual test with an element of the trace-dual ideal. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module Real
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField Classical nonZeroDivisors RealInnerProductSpace ComplexConjugate
variable {K : Type} [Field K] [NumberField K]

variable (I : (Frac K)ˣ) {r : InfinitePlace K → ℝ}
def rescale (r : InfinitePlace K → ℝ) := scale (fun v => (r v)⁻¹) 1

def lattice (r : InfinitePlace K → ℝ) : Submodule ℤ (Arch K) :=
  (idealLattice K I).map ((rescale r).restrictScalars ℤ)

theorem lattice_point (x : K) (hx : x ∈ (I:Set K)) :
    rescale r (mixedEmbedding K x) ∈ lattice I r :=
  ⟨_,(mem_idealLattice K I).mpr ⟨x,hx,rfl⟩,rfl⟩

theorem basis_image (i) :
    (fractionalIdealLatticeBasis K I) i ∈ idealLattice K I := by
  rw [← span_idealLatticeBasis]
  exact Submodule.subset_span (Set.mem_range_self i)

theorem lattice_full (hr : ∀ w, 0 < r w) :
    Submodule.span ℝ (lattice I r : Set (Arch K)) = ⊤ := by
  have full : Submodule.span ℝ (idealLattice K I : Set (mixedSpace K)) = ⊤ := by
    rw [← top_le_iff,← (fractionalIdealLatticeBasis K I).span_eq]
    exact Submodule.span_mono (Set.range_subset_iff.mpr (basis_image I))
  change Submodule.span ℝ ((rescale r) '' (idealLattice K I : Set (mixedSpace K))) = ⊤
  rw [Submodule.span_image,full,Submodule.map_top,LinearMap.range_eq_top]
  exact scale_onto (fun w => inv_pos.mpr (hr w))

theorem trace_dual (hr : ∀ w, 0 < r w) {u : Arch K} (h : IntegralPairing (lattice I r) u) :
    ∃ y ∈ FractionalIdeal.dual ℤ ℚ I.val, u = scale r (-1) (mixedEmbedding K y) := by
  let B := basisOfFractionalIdeal K I
  let M := fractionalIdealLatticeBasis K I
  have row (i) : ∃ n : ℤ, ⟪u,rescale r (M i)⟫ = n :=
    h _ ⟨_,basis_image I i,rfl⟩
  choose a ha using row
  let D := (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) B
  let y := ∑ i, (a i : ℚ) • D i
  have pairing (i) : Algebra.traceForm ℚ K y (B i) = a i := by
    simp [y,D,LinearMap.sum_apply,LinearMap.BilinForm.apply_dualBasis_left]
  let v := scale r (-1) (mixedEmbedding K y)
  have pair (x : K) : ⟪v,rescale r (mixedEmbedding K x)⟫ = ((Algebra.traceForm ℚ K y x:ℚ) : ℝ) :=
    trace_pairing hr x y
  have eq : u = v := by
    have hlin : (innerₛₗ ℝ u).comp (rescale r) = (innerₛₗ ℝ v).comp (rescale r) := by
      apply M.ext
      intro i
      change ⟪u,rescale r (M i)⟫ = ⟪v,rescale r (M i)⟫
      rw [ha i,show M i = mixedEmbedding K (B i) from fractionalIdealLatticeBasis_apply K I i,
        pair,pairing,Rat.cast_intCast]
    have all (z : Arch K) : ⟪u,z⟫ = ⟪v,z⟫ := by
      obtain ⟨x,rfl⟩ := scale_onto (fun w => inv_pos.mpr (hr w)) z
      exact LinearMap.congr_fun hlin x
    apply sub_eq_zero.mp
    exact inner_self_eq_zero.mp (show ⟪u-v,u-v⟫ = 0 by rw [inner_sub_left,all,sub_self])
  refine ⟨y, (FractionalIdeal.mem_dual I.ne_zero).mpr ?_,eq⟩
  intro x hx
  obtain ⟨n,he⟩ := h _ (lattice_point I x hx)
  rw [eq,pair] at he
  exact ⟨n,by rw [eq_intCast]; exact_mod_cast he.symm⟩

theorem dual_length (hr : ∀ w, 0 < r w)
    (large : (finrank ℚ K:ℝ)^(finrank ℚ K) * (FractionalIdeal.absNorm I.val:ℝ) *
        (NumberField.discr K).natAbs ≤ ∏ w, (r w)^w.mult)
    (u : Arch K) (h : IntegralPairing (lattice I r) u) (ne : u ≠ 0) :
    (finrank ℚ K:ℝ)^3 ≤ ‖u‖^2 := by
  obtain ⟨y,hy,rfl⟩ := trace_dual I hr h
  have ny : y ≠ 0 := by rintro rfl; simp at ne
  rw [norm_scale r (by norm_num : (-1:ℝ)^2=1)]
  simp_rw [normAtPlace_apply]
  apply mean_bound
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib,InfinitePlace.prod_eq_abs_norm]
  have low : (1:ℝ) ≤ (↑|Algebra.norm ℚ y|:ℝ) * (FractionalIdeal.absNorm I.val:ℝ) *
      (NumberField.discr K).natAbs := by exact_mod_cast norm_lower I y hy ny
  have pos : 0 ≤ (↑|Algebra.norm ℚ y|:ℝ) := by positivity
  have q := mul_le_mul_of_nonneg_right large pos
  exact (le_mul_of_one_le_right (by positivity) low).trans
    ((le_of_eq (by ring)).trans q)

theorem translated_ideal (hr : ∀ w, 0 < r w)
    (large : (finrank ℚ K:ℝ)^(finrank ℚ K) * (FractionalIdeal.absNorm I.val:ℝ) *
        (NumberField.discr K).natAbs ≤ ∏ w, (r w)^w.mult) (x : mixedSpace K) :
    ∃ y ∈ (I:Set K), ∀ w, normAtPlace w (x-mixedEmbedding K y) ≤ r w := by
  obtain ⟨_,⟨u,hu,rfl⟩,d⟩ := unit_ball (arch_dimension K) Module.finrank_pos
    (lattice I r) (lattice_full I hr) (dual_length I hr large) (rescale r x)
  obtain ⟨y,hy,rfl⟩ := (mem_idealLattice K I).mp hu
  exact ⟨y,hy,bound_coordinate hr _ (by rw [map_sub]; exact d)⟩
end AtgCheck.Transfer
