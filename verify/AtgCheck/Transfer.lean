import OAI.NumberTheory.Transcendence.Arith.Place.Defs
import OAI.NumberTheory.Transcendence.Tensor.Robust.Table
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-! Local corrections in §16.4. A tensor is treated one entry at a time.
All finite places, including places over two, are quantified here. -/
namespace AtgCheck
open OAI.NumberTheory.Transcendence
open IsDedekindDomain NumberField
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

/-- Scalar lifts in the joint denominator ideal suffice term by term. -/
theorem lift_sum {ι : Type} (s : Finset ι) (v : Arith.FinPlace K) (q : ℕ)
    (c u a : ι → K)
    (h : ∀ i ∈ s, v.valuation K ((a i - u i) * c i) ≤ v.valuation K (2^q)) :
    v.valuation K ((∑ i ∈ s, a i * c i) - ∑ i ∈ s, u i * c i) ≤
      v.valuation K (2^q) := by
  rw [← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro i hi
  rw [← sub_mul]
  exact h i hi

theorem local_to_integral (x : K) (q : ℕ)
    (h : ∀ v : Arith.FinPlace K, v.valuation K x ≤ v.valuation K (2^q)) :
    ∃ y : 𝓞 K, x = (2:ℚ)^q • (y:K) := by
  have hi : x / 2^q ∈ (algebraMap (𝓞 K) K).range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    rw [map_div₀, div_le_one₀]
    · exact h v
    · exact pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero q (by norm_num : (2:K) ≠ 0)))
  obtain ⟨y, hy⟩ := hi
  refine ⟨y, ?_⟩
  rw [Algebra.smul_def, map_pow, map_ofNat]
  change x = (2:K)^q * algebraMap (𝓞 K) K y
  rw [hy, mul_div_cancel₀ _ (pow_ne_zero q (by norm_num : (2:K) ≠ 0))]

theorem trace_multiple (x : K) (q : ℕ)
    (h : ∀ v : Arith.FinPlace K, v.valuation K x ≤ v.valuation K (2^q)) :
    ∃ z : ℤ, Algebra.trace ℚ K x = (2:ℚ)^q * z := by
  obtain ⟨y, rfl⟩ := local_to_integral x q h
  exact ⟨Algebra.trace ℤ (𝓞 K) y, by rw [map_smul, smul_eq_mul, Algebra.coe_trace_int]⟩

/-- If each correction matches the target at its own prime and vanishes
at the others, the corrected trace is in 2^q ℤ. -/
theorem corrected_trace (x : K) (q : ℕ) (s : Finset (Arith.FinPlace K))
    (m : Arith.FinPlace K → K)
    (target : ∀ v ∈ s, v.valuation K (x - m v) ≤ v.valuation K (2^q))
    (outside : ∀ v ∉ s, v.valuation K x ≤ v.valuation K (2^q))
    (other : ∀ w ∈ s, ∀ v, v ≠ w → v.valuation K (m w) ≤ v.valuation K (2^q)) :
    ∃ z : ℤ, Algebra.trace ℚ K (x - ∑ w ∈ s, m w) = (2:ℚ)^q * z := by
  apply trace_multiple
  intro v
  by_cases hv : v ∈ s
  · rw [← Finset.add_sum_erase s m hv, ← sub_sub]
    exact Valuation.map_sub_le _ (target v hv)
      (Valuation.map_sum_le _ fun w hw =>
        other w (Finset.mem_erase.mp hw).2 v (Finset.mem_erase.mp hw).1.symm)
  · exact Valuation.map_sub_le _ (outside v hv)
      (Valuation.map_sum_le _ fun w hw => other w hw v (by rintro rfl; contradiction))

theorem trace_divBy (x : ℚ) (q : ℕ) (h : ∃ z : ℤ, x = (2:ℚ)^q * z) :
    Tensor.Robust.DivBy (x:ℂ) q := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨z, by simp⟩
end AtgCheck
