import AtgCheck.S16Coset
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Lemma 16.3. An element in all local balls at the exact weighted
threshold, including arbitrary centers in nonarchimedean completions. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module Real OAI.NumberTheory.Transcendence
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField Classical nonZeroDivisors RealInnerProductSpace ComplexConjugate
variable {K : Type} [Field K] [NumberField K]
open Arith IsDedekindDomain


abbrev Local (v : FinPlace K) := (Place.fin v).Completion
abbrev Infinity (w : InfinitePlace K) := (Place.inf w).Completion

def archCenter (a : ∀ w : InfinitePlace K, Infinity w) : mixedSpace K :=
  (fun w => (Place.inf w.val).extend (embedding_of_isReal w.property)
    (norm_embedding_of_isReal w.property) (a w),
   fun w => (Place.inf w.val).extend w.val.embedding (norm_embedding_eq w.val) (a w))

theorem difference (a : ∀ w : InfinitePlace K, Infinity w) (x : K) (w : InfinitePlace K) :
    normAtPlace w (archCenter a - mixedEmbedding K x) =
      ‖algebraMap K (Infinity w) x - a w‖ := by
  rw [norm_sub_rev]
  rcases w.isReal_or_isComplex with hw|hw
  · let h := (Place.inf w).extend (embedding_of_isReal hw) (norm_embedding_of_isReal hw)
    rw [normAtPlace_apply_of_isReal hw]
    change ‖h (a w) - embedding_of_isReal hw x‖ = _
    rw [← (Place.inf w).extend_apply (embedding_of_isReal hw) (norm_embedding_of_isReal hw) x,
      ← map_sub]
    exact (Place.inf w).norm_extend (embedding_of_isReal hw) (norm_embedding_of_isReal hw) _
  let h := (Place.inf w).extend w.embedding (norm_embedding_eq w)
  rw [normAtPlace_apply_of_isComplex hw]
  change ‖h (a w) - w.embedding x‖ = _
  rw [← (Place.inf w).extend_apply w.embedding (norm_embedding_eq w) x,← map_sub]
  exact (Place.inf w).norm_extend w.embedding (norm_embedding_eq w) _

def threshold (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.logb 2 (finrank ℚ K : ℝ) + Real.logb 2 (NumberField.discr K).natAbs / (finrank ℚ K)

theorem product_bits {ι : Type} (d : ι → ℕ) (n : ℕ) (hn : 0 < n) (x : ι → ℝ) (s : Finset ι) :
    (2:ℝ)^((n:ℝ) * ∑ i ∈ s, ((d i:ℝ)/n)*x i) = ∏ i ∈ s, ((2:ℝ)^x i)^(d i) := by
  rw [Finset.mul_sum,Real.rpow_sum_of_pos (by norm_num)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  congr 1
  field_simp

theorem product_bound (a : InfinitePlace K → ℝ) (b : FinPlace K → ℝ) (s : Finset (FinPlace K))
    (h : threshold K ≤ (∑ w, (Place.inf w).weight * a w) +
      ∑ v ∈ s, (Place.fin v).weight * b v) :
    (finrank ℚ K:ℝ)^(finrank ℚ K) * (NumberField.discr K).natAbs ≤
       (∏ w, ((2:ℝ)^a w)^w.mult) * ∏ v ∈ s, ((2:ℝ)^b v)^v.deg := by
  have hn : 0 < finrank ℚ K := Module.finrank_pos
  have hn' : 0 < (finrank ℚ K:ℝ) := by exact_mod_cast hn
  have hd : 0 < ((NumberField.discr K).natAbs:ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have p := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (mul_le_mul_of_nonneg_left h hn'.le)
  simp only [threshold,Place.weight,Place.deg_fin,Place.deg_inf] at p
  rw [mul_add,mul_div_cancel₀ _ hn'.ne',mul_comm (finrank ℚ K:ℝ),Real.rpow_add (by norm_num),
    Real.rpow_mul_natCast (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) hn',
    Real.rpow_logb (by norm_num) (by norm_num) hd,mul_add,Real.rpow_add (by norm_num),
    product_bits InfinitePlace.mult _ hn,product_bits FinPlace.deg _ hn] at p
  exact p

/-- Closed balls at every place. The scale is the binary logarithm of
the radius, the weight is OpenAI's local degree divided by the field degree. -/
theorem covering (s : Finset (FinPlace K))
    (a : InfinitePlace K → ℝ) (b : FinPlace K → ℝ)
    (x : ∀ w : InfinitePlace K, Infinity w) (y : ∀ v : FinPlace K, Local v)
    (value : ∀ v, ∃ z : K, v.abv z = (2:ℝ)^b v)
    (units : ∀ v ∉ s, y v = 0 ∧ b v = 0)
    (h : threshold K ≤ (∑ w, (Place.inf w).weight * a w) +
      ∑ v ∈ s, (Place.fin v).weight * b v) :
    ∃ z : K, (∀ w, ‖algebraMap K (Infinity w) z - x w‖ ≤ (2:ℝ)^a w) ∧
      (∀ v, ‖algebraMap K (Local v) z - y v‖ ≤ (2:ℝ)^b v) := by
  have approx (v : FinPlace K) :
      ∃ u : K, ‖algebraMap K (Local v) u - y v‖ ≤ (2:ℝ)^b v ∧ (v ∉ s → u = 0) := by
    by_cases hv : v ∈ s
    · obtain ⟨u,hu⟩ := (Place.fin v).denseRange_algebraMap.exists_dist_lt (y v)
        (by positivity : (0:ℝ) < (2:ℝ)^b v)
      exact ⟨u,by simpa only [dist_eq_norm_sub',Local] using hu.le,fun hc => (hc hv).elim⟩
    exact ⟨0,by simp [(units v hv).1,(units v hv).2]⟩
  choose u hu using approx
  let f : FiniteBalls K :=
    ⟨s,u,fun v => (2:ℝ)^b v,fun _ => by positivity,value,fun v hv =>
      ⟨(hu v).2 hv,by rw [(units v hv).2,Real.rpow_zero]⟩⟩
  obtain ⟨z,hz,hv⟩ := f.cover (r:=fun w => (2:ℝ)^a w) (fun _ => by positivity)
    (product_bound a b s h) (archCenter x)
  refine ⟨z,fun w => (difference x z w).symm.le.trans (hz w),fun v => ?_⟩
  rw [← sub_add_sub_cancel _ (algebraMap K (Local v) (u v)) _]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  refine max_le ?_ (hu v).1
  rw [← map_sub,Place.norm_algebraMap]
  exact hv v

end AtgCheck.Transfer
