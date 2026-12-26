import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.RingTheory.Trace.Basic
import AtgCheck.S16Cover

/-! Coordinates for the weighted Archimedean lattice in Lemma 16.3. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module Real
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField Classical nonZeroDivisors RealInnerProductSpace ComplexConjugate
variable {K : Type} [Field K] [NumberField K]

abbrev Arch (K : Type) [Field K] [NumberField K] := EuclideanSpace ℝ (index K)

def weight (r : InfinitePlace K → ℝ) (s : ℝ) : index K → ℝ
  | .inl w => r w
  | .inr (w,i) => √2 * r w * (if i = 0 then 1 else s)

def scale (r : InfinitePlace K → ℝ) (s : ℝ) : mixedSpace K →ₗ[ℝ] Arch K :=
  ((EuclideanSpace.equiv _ ℝ).symm.toLinearMap) ∘ₗ
    (LinearMap.mul ℝ (index K → ℝ) (weight r s)) ∘ₗ (stdBasis K).equivFun.toLinearMap

theorem scale_coordinate (r : InfinitePlace K → ℝ) (s : ℝ) (x : mixedSpace K) (i : index K) :
    scale r s x i = weight r s i * (stdBasis K).repr x i := rfl

theorem arch_dimension (K : Type) [Field K] [NumberField K] :
    finrank ℝ (Arch K) = finrank ℚ K := by
  rw [finrank_euclideanSpace, Fintype.card_congr (indexEquiv K), Embeddings.card]

theorem scale_onto {r : InfinitePlace K → ℝ} (hr : ∀ v, 0 < r v) :
    Function.Surjective (scale r 1) := by
  intro y
  let x := (stdBasis K).equivFun.symm (fun i => y i / weight r 1 i)
  use x
  ext i
  have h : weight r 1 i ≠ 0 := by
    rcases i with w|⟨w,i⟩
    · exact (hr w).ne'
    simp [weight, (hr w).ne']
  rw [scale_coordinate,← Basis.equivFun_apply]
  unfold x
  simp only [LinearEquiv.apply_symm_apply,mul_div_cancel₀ _ h]

theorem norm_scale (r : InfinitePlace K → ℝ) {s : ℝ} (hs : s^2=1) (x : mixedSpace K) :
    ‖scale r s x‖^2 = ∑ w, (w.mult:ℝ)*(r w * normAtPlace w x)^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type,
    InfinitePlace.sum_eq_sum_add_sum]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    simp [scale_coordinate,weight,mult_isReal,normAtPlace_apply_of_isReal w.property,
      Real.norm_eq_abs,mul_pow]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Fin.sum_univ_two,scale_coordinate,weight,if_true,show (1:Fin 2) ≠ 0 by decide,if_false,
    stdBasis_apply_isComplex_fst,stdBasis_apply_isComplex_snd,mult_isComplex,
    normAtPlace_apply_of_isComplex w.property,Nat.cast_ofNat,Real.norm_eq_abs,
    sq_abs,mul_pow,hs,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem bound_coordinate {r : InfinitePlace K → ℝ} (hr : ∀ v, 0 < r v)
    (x : mixedSpace K) (h : ‖scale (fun w => (r w)⁻¹) 1 x‖ ≤ 1) (w : InfinitePlace K) :
    normAtPlace w x ≤ r w := by
  have sq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_scale _ (one_pow _),one_pow] at sq
  have s := (Finset.single_le_sum (f:=fun w : InfinitePlace K =>
      (w.mult:ℝ)*((r w)⁻¹ * normAtPlace w x)^2) (fun i _ => by positivity)
    (Finset.mem_univ w)).trans sq
  have hw : (1:ℝ) ≤ w.mult := by exact_mod_cast mult_pos (w:=w)
  have le := (le_mul_of_one_le_left (sq_nonneg _) hw).trans s
  have z : (r w)⁻¹ * normAtPlace w x ≤ 1 := by nlinarith
  simpa using (inv_mul_le_iff₀ (hr w)).mp z

theorem mean_bound (z : InfinitePlace K → ℝ)
    (h : (finrank ℚ K : ℝ)^(finrank ℚ K) ≤ ∏ w, (z w) ^ w.mult) :
    (finrank ℚ K : ℝ)^3 ≤ ∑ w, (w.mult:ℝ)*(z w)^2 := by
  let n := finrank ℚ K
  have hn : (0:ℝ) < n := by exact_mod_cast Module.finrank_pos
  have he : ∑ w : InfinitePlace K, (w.mult:ℝ) = n := by exact_mod_cast sum_mult_eq
  have am := Real.geom_mean_le_arith_mean Finset.univ (fun w : InfinitePlace K => (w.mult:ℝ))
    (fun w => z w ^ 2) (fun _ _ => by positivity) (he.symm ▸ hn) (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_natCast,he] at am
  have low : ((n:ℝ)^2)^n ≤ ∏ w, (z w ^ 2) ^ w.mult := by
    rw [pow_right_comm]
    refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun w _ => pow_right_comm ..
  have b := (Real.rpow_le_rpow (by positivity) low (inv_nonneg.mpr hn.le)).trans am
  rw [← Real.rpow_natCast,← Real.rpow_mul (sq_nonneg _),mul_inv_cancel₀ hn.ne',Real.rpow_one,
      le_div_iff₀ hn] at b
  exact (pow_succ (n:ℝ) 2).le.trans b

theorem trace_sum (x : K) :
    (Algebra.trace ℚ K x : ℂ) = ∑ σ : K →+* ℂ, σ x := by
  rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun σ => rfl).symm

theorem trace_pairing {r : InfinitePlace K → ℝ} (hr : ∀ v, 0 < r v) (x y : K) :
    ⟪scale r (-1) (mixedEmbedding K y), scale (fun v => (r v)⁻¹) 1 (mixedEmbedding K x)⟫ =
       ((Algebra.traceForm ℚ K y x : ℚ) : ℝ) := by
  have h := congrArg Complex.re (trace_sum (y*x))
  rw [← Complex.ofReal_ratCast, Complex.ofReal_re,Complex.re_sum,
    ← Equiv.sum_comp (indexEquiv K), Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  rw [Algebra.traceForm_apply,h,PiLp.inner_apply,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.inner_apply, scale_coordinate, scale_coordinate, weight, weight,
      stdBasis_apply_isReal, stdBasis_apply_isReal,mixedEmbedding_apply_isReal,
      mixedEmbedding_apply_isReal,indexEquiv_apply_isReal,
      ← embedding_of_isReal_apply w.property,Complex.ofReal_re,map_mul]
    have := hr w
    field_simp
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [Real.inner_apply, scale_coordinate,weight,if_true,show (1:Fin 2) ≠ 0 by decide,if_false,
    stdBasis_apply_isComplex_fst,stdBasis_apply_isComplex_snd,mixedEmbedding_apply_isComplex,
    indexEquiv_apply_isComplex_fst,indexEquiv_apply_isComplex_snd]
  have hc (a : K) :
      (ComplexEmbedding.conjugate w.val.embedding a).re = (w.val.embedding a).re := rfl
  rw [hc,map_mul,Complex.mul_re]
  have := hr w
  field_simp
  ring_nf
  norm_num
  ring

end AtgCheck.Transfer
