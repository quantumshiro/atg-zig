import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Positivity

/-! Analytic steps of the rank argument over the complex numbers. -/
namespace AtgCheck
open scoped Matrix Matrix.Norms.Frobenius ComplexConjugate ComplexOrder
open Matrix

variable {ι : Type} [Fintype ι]

theorem frob_sq (A : Matrix ι ι ℂ) :
    ‖A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [Matrix.frobenius_norm_def]
  simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (by positivity)

theorem gram_entry (A : Matrix ι ι ℂ) (j : ι) :
    (Aᴴ * A) j j = ↑(∑ i, ‖A i j‖^2) := by
  simp [Matrix.mul_apply, Complex.conj_mul']

theorem gram_trace (A : Matrix ι ι ℂ) : (Aᴴ * A).trace = ↑(‖A‖^2 : ℝ) := by
  rw [frob_sq, Finset.sum_comm, Matrix.trace]
  simp only [diag_apply, gram_entry, Complex.ofReal_sum]

theorem prod_mean [Nonempty ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / Fintype.card ι) ^ Fintype.card ι := by
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) z
    (by simp) (by simpa using Fintype.card_pos (α := ι)) (fun i _ => hz i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h
  have h' := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (s := Finset.univ) fun i _ => hz i) _) h (Fintype.card ι)
  rwa [Real.rpow_inv_natCast_pow (Finset.prod_nonneg fun i _ => hz i)
    Fintype.card_pos.ne'] at h'

variable [DecidableEq ι]

theorem gram_det (A : Matrix ι ι ℂ) :
    (Aᴴ*A).det = ↑(‖A.det‖^2 : ℝ) := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose]
  simp [Complex.conj_mul']

theorem det_bound_squared [Nonempty ι] (A : Matrix ι ι ℂ) :
    ‖A.det‖^2 ≤ (‖A‖^2 / Fintype.card ι) ^ Fintype.card ι := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self A
  have hh := hp.isHermitian
  have hprod : ‖A.det‖^2 = ∏ i, hh.eigenvalues i := by
    apply Complex.ofReal_injective
    rw [← gram_det, hh.det_eq_prod_eigenvalues, Complex.ofReal_prod]
    rfl
  have hsum : ‖A‖^2 = ∑ i, hh.eigenvalues i := by
    apply Complex.ofReal_injective
    rw [← gram_trace, hh.trace_eq_sum_eigenvalues, Complex.ofReal_sum]
    rfl
  rw [hprod, hsum]
  exact prod_mean _ hp.eigenvalues_nonneg


theorem frob_mul_unitary (X : Matrix ι ι ℂ) (U : unitary (Matrix ι ι ℂ)) :
    ‖X * U.val‖^2 = ‖X‖^2 := by
  apply Complex.ofReal_injective
  rw [← gram_trace, ← gram_trace, conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ Xᴴ, Matrix.trace_mul_cycle, ← star_eq_conjTranspose,
    U.property.2, Matrix.one_mul]

/-- Each kernel vector contributes one to the squared error. -/
theorem rank_perturbation (A : Matrix ι ι ℂ) :
    (Fintype.card ι : ℝ) ≤ A.rank + ‖1 - A‖^2 := by
  classical
  let h := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  let U := h.eigenvectorUnitary
  have col_bound (j : ι) : (1:ℝ) ≤ (if h.eigenvalues j ≠ 0 then 1 else 0) +
      ∑ i, ‖((1-A) * U.val) i j‖^2 := by
    split_ifs with hj
    · exact le_add_of_nonneg_right (by positivity)
    push Not at hj
    have hk : A *ᵥ (U.val.col j) = 0 := by
      apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero _ _).mp
      rw [show U.val.col j = ⇑(h.eigenvectorBasis j) from h.eigenvectorUnitary_col_eq j,
        h.mulVec_eigenvectorBasis, hj, zero_smul]
    have he (i : ι) : ((1-A) * U.val) i j = U.val i j := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
      exact sub_eq_self.mpr (congrFun hk i)
    have hu : ∑ i, ‖U.val i j‖^2 = (1:ℝ) := by
      apply Complex.ofReal_injective
      rw [← gram_entry, ← star_eq_conjTranspose, Unitary.coe_star_mul_self,
        Matrix.one_apply_eq, Complex.ofReal_one]
    simp_rw [he, hu, zero_add]
    exact le_rfl
  have all := Finset.sum_le_sum (s := Finset.univ) (fun j _ => col_bound j)
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_comm (f := fun j i =>
    ‖((1-A) * U.val) i j‖^2), ← frob_sq, frob_mul_unitary] at all
  rw [← Matrix.rank_conjTranspose_mul_self, h.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  simpa using all


omit [DecidableEq ι] in
theorem independent_rows {κ : Type} [Fintype κ] (A : Matrix ι κ ℂ)
    (n : ℕ) (hn : A.rank = n) :
    ∃ r : Fin n ↪ ι, LinearIndependent ℂ (A.submatrix r id).row := by
  classical
  obtain ⟨τ, f, hf, hspan, hli⟩ := exists_linearIndependent' ℂ A.row
  let _ : Fintype τ := Fintype.ofInjective f hf
  have hc : Fintype.card τ = n := by
    rw [← hn, A.rank_eq_finrank_span_row, ← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  let e := Fintype.equivFinOfCardEq hc
  exact ⟨e.symm.toEmbedding.trans ⟨f,hf⟩, hli.comp e.symm e.symm.injective⟩

omit [DecidableEq ι] in
theorem exists_minor (A : Matrix ι ι ℂ) :
    ∃ r c : Fin A.rank ↪ ι, (A.submatrix r c).det ≠ 0 := by
  obtain ⟨r, hr⟩ := independent_rows A _ rfl
  obtain ⟨c, hc⟩ := independent_rows (A.submatrix r id)ᵀ A.rank
    (by rw [Matrix.rank_transpose, hr.rank_matrix, Fintype.card_fin])
  refine ⟨r, c, ?_⟩
  have h : LinearIndependent ℂ (A.submatrix r c).col := hc
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp h)).ne_zero


variable {κ : Type} [Fintype κ]

omit [DecidableEq ι] in
theorem sum_on_embedding (e : κ ↪ ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ j, f (e j) ≤ ∑ i, f i := by
  rw [← Finset.sum_map (Finset.univ : Finset κ) e f]
  exact Finset.sum_le_univ_sum_of_nonneg hf

theorem submatrix_norm (A : Matrix ι ι ℂ) (r c : κ ↪ ι) : ‖A.submatrix r c‖ ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frob_sq, frob_sq]
  refine le_trans ?_ (sum_on_embedding r (fun i => ∑ j, ‖A i j‖^2) (by intro i; positivity))
  exact Finset.sum_le_sum fun i _ => sum_on_embedding c (fun j => ‖A (r i) j‖^2) (fun _ => sq_nonneg _)

theorem identity_submatrix_norm (r c : κ ↪ ι) :
    ‖(1 : Matrix ι ι ℂ).submatrix r c‖ ≤ Real.sqrt (Fintype.card κ) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [frob_sq, Real.sq_sqrt (by positivity)]
  have h (i : κ) : ∑ j, ‖(1 : Matrix ι ι ℂ) (r i) (c j)‖^2 ≤ (1 : ℝ) := by
    apply le_trans (sum_on_embedding c (fun j => ‖(1 : Matrix ι ι ℂ) (r i) j‖^2)
      (by intro j; positivity))
    simp [Matrix.one_apply, apply_ite (norm : ℂ → ℝ), ite_pow]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem det_norm_le [Nonempty ι] (A : Matrix ι ι ℂ) (u : ℝ) (hu : 0 ≤ u)
    (ha : ‖A‖ ≤ Real.sqrt (Fintype.card ι) * u) : ‖A.det‖ ≤ u^Fintype.card ι := by
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans (det_bound_squared A)
  rw [pow_right_comm]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by positivity), mul_comm]
  simpa only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card ι:ℝ))] using
    pow_le_pow_left₀ (norm_nonneg _) ha 2

end AtgCheck
