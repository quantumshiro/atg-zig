import AtgCheck.SubstitutionPath

/-! An explicit finite sum of weighted integer coefficients for every
retained entry, with an exponent bound for each individual term. -/
noncomputable section
namespace AtgCheck.Substitution
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Templates Templates.Batch Paper
open scoped Classical


def SeriesAt (v : ℝ) (x : ℚ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : J → ℤ) (d : J → ℤ),
    (∀ j, |(d j : ℝ)| ≤ v) ∧ x = ∑ j, (2:ℚ)^(d j)*a j

namespace SeriesAt
variable {I : Type} [Fintype I] {v u : ℝ} {x : ℚ}

lemma zero (v : ℝ) : SeriesAt v 0 :=
  ⟨Empty,inferInstance,fun _ => 0,fun _ => 0,by simp,by simp⟩

lemma power (d : ℤ) (h : |(d:ℝ)| ≤ v) : SeriesAt v (2^d) :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => d,fun _ => h,by simp⟩

lemma mono (h : SeriesAt u x) (le : u ≤ v) : SeriesAt v x := by
  obtain ⟨J,f,a,d,b,s⟩ := h
  exact ⟨J,f,a,d,fun j => (b j).trans le,s⟩

lemma sum {f : I → ℚ} (h : ∀ i, SeriesAt v (f i)) : SeriesAt v (∑ i, f i) := by
  choose J fin a d b s using h
  let : ∀ i, Fintype (J i) := fin
  refine ⟨Σ i, J i,inferInstance,fun i => a i.1 i.2,fun i => d i.1 i.2,
    fun i => b i.1 i.2,?_⟩
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => s i

lemma prod {f : I → ℚ} {w : I → ℝ} (h : ∀ i, SeriesAt (w i) (f i)) :
    SeriesAt (∑ i, w i) (∏ i, f i) := by
  choose J fin a d b s using h
  let : ∀ i, Fintype (J i) := fin
  refine ⟨∀ i, J i,inferInstance,fun j => ∏ i, a i (j i),fun j => ∑ i, d i (j i),?_,?_⟩
  · intro j
    rw [Int.cast_sum]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => b i (j i))
  simp_rw [s]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_mul_distrib,Int.cast_prod,Sparse.prod_two]

lemma shift (h : SeriesAt u x) {d : ℤ} (hd : |(d:ℝ)| ≤ v) :
    SeriesAt (v+u) ((2:ℚ)^d*x) := by
  obtain ⟨I,fin,a,k,b,s⟩ := h
  refine ⟨I,fin,a,fun i => d+k i,?_,?_⟩
  · intro i
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hd (b i))
  rw [s,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),mul_assoc]

end SeriesAt

end AtgCheck.Substitution
