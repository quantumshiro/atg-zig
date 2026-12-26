import AtgCheck.S16FiniteMultiplier
import AtgCheck.S16Truncate
import AtgCheck.Transfer

/-! Real and complex embeddings contribute with their actual
multiplicity to the trace. A coefficient 1/e at the special place
reconstructs the real target once. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

open OAI.NumberTheory.Transcendence.TensorRate.Copy Multiplier
open NumberField.InfinitePlace
namespace Trace

abbrev Emb (K : Type) [Field K] := K →+* ℂ

abbrev Chosen (s : Finset (InfinitePlace K)) := {σ : Emb K // mk σ ∈ s}
abbrev Rest (s : Finset (InfinitePlace K)) := {σ : Emb K // mk σ ∉ s}

lemma places (s : Finset (InfinitePlace K)) (h : 0 < mass s) :
    Nonempty (Chosen s) := by
  have ne : s.Nonempty := by
    by_contra! e
    simp [e,Multiplier.mass] at h
  obtain ⟨w,hw⟩ := ne
  exact ⟨⟨w.embedding,by simpa using hw⟩⟩

lemma count (s : Finset (InfinitePlace K)) : Fintype.card (Chosen s) ≤ finrank ℚ K := by
  rw [←Embeddings.card K ℂ]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

lemma count_rest (s : Finset (InfinitePlace K)) : Fintype.card (Rest s) ≤ finrank ℚ K := by
  rw [←Embeddings.card K ℂ]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

def expected (ι : InfinitePlace K) (σ : Emb K) := σ (focus ι (mk σ))

lemma expectation (ι : InfinitePlace K) : ∑ σ : Emb K, expected ι σ = 1 := by
  have e (σ : Emb K) : expected ι σ = if mk σ = ι then (ι.mult:ℂ)⁻¹ else 0 := by
    simp [expected,focus,apply_ite σ]
  have pos : (ι.mult:ℂ) ≠ 0 := by exact_mod_cast (mult_pos (w:=ι)).ne'
  simp_rw [e]
  rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,card_filter_mk_eq,mul_inv_cancel₀ pos]

omit [NumberField K] in
lemma expected_bound (ι : InfinitePlace K) (σ : Emb K) : ‖expected ι σ‖ ≤ 1 := by
  unfold expected focus
  split
  · rw [map_inv₀,map_natCast,norm_inv,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast mult_pos (w:=ι))
  simp

def trace (ξ : K) (U : I → K) (i : I) : ℂ := Algebra.trace ℚ K (ξ*U i)

omit [Fintype I] in
lemma trace_eq (ξ : K) (U : I → K) : trace ξ U = ∑ σ : Emb K, σ ξ • (σ ∘ U) := by
  funext i
  rw [trace,trace_sum,Finset.sum_apply]
  exact sum_congr rfl fun σ _ => map_mul σ _ _

omit [Fintype I] in
lemma grid {q : ℕ} (ξ : K) (U : I → K)
    (h : ∀ v : FinPlace K, ∀ i, v.abv (ξ * U i) ≤ v.abv (2^q)) (i : I) :
    Tensor.Robust.DivBy (trace ξ U i) q :=
  trace_divBy _ _ (trace_multiple _ _ fun v => (v.abv_le_iff ..).mp (h v i))

lemma plus (x y : I → ℂ) : fro (x+y) ≤ fro x + fro y := by
  simp only [fro_norm]
  exact norm_add_le ..

lemma times {c : ℂ} {y : I → ℂ} {A B : ℝ} (h : ‖c‖ ≤ A) (p : fro y ≤ B) :
    fro (c • y) ≤ A*B := by
  rw [fro_smul]
  exact mul_le_mul h p (fro_nonneg _) ((norm_nonneg _).trans h)

omit [Fintype I] in
lemma identified (ι : InfinitePlace K) (s : Finset (InfinitePlace K)) (outside : ι ∉ s)
    (Y : I → ℂ) : ∑ σ : Rest s, expected ι σ.val • Y = Y := by
  have e := expectation ι
  rw [←Fintype.sum_subtype_add_sum_subtype (fun σ : Emb K => mk σ ∈ s)] at e
  have z (σ : Chosen s) : expected ι σ.val = 0 := by
    have ne : mk σ.val ≠ ι := fun h => outside (h ▸ σ.property)
    simp [expected,focus,ne]
  rw [sum_eq_zero (fun σ _ => z σ),zero_add] at e
  rw [←sum_smul,e,one_smul]

end Trace
end AtgCheck.Transfer
