import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-! The absolute norm of a nonzero element of the trace-dual ideal. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module Real
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField Classical nonZeroDivisors RealInnerProductSpace ComplexConjugate
variable {K : Type} [Field K] [NumberField K]
open FractionalIdeal

abbrev Frac (K : Type) [Field K] := FractionalIdeal (𝓞 K)⁰ K

theorem norm_ge_one {I : Frac K} (hi : I ≠ 0) (h : I ≤ 1) :
    1 ≤ absNorm I := by
  obtain ⟨J,rfl⟩ := le_one_iff_exists_coeIdeal.mp h
  rw [coeIdeal_absNorm]
  have hp := Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr (show J ∈ (Ideal (𝓞 K))⁰ from by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    rintro rfl
    exact hi (by simp))
  exact_mod_cast hp

theorem norm_lower (I : (Frac K)ˣ) (y : K)
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ I.val) (ne : y ≠ 0) :
    1 ≤ |Algebra.norm ℚ y| * absNorm I.val * (NumberField.discr K).natAbs := by
  let P := spanSingleton (𝓞 K)⁰ y
  let D : Frac K := ↑(differentIdeal ℤ (𝓞 K))
  have hd : D ≠ 0 := by
    rw [show D = _ from coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)]
    simp
  have h : P * I.val * D ≤ 1 := by
    have le : P * I.val ≤ FractionalIdeal.dual ℤ ℚ (1:Frac K) :=
      (le_dual_iff ℤ ℚ I.ne_zero).mp (spanSingleton_le_iff_mem.mpr hy)
    rwa [← le_mul_inv_iff₀ (pos_iff_ne_zero.2 hd),one_mul,
      show D = _ from coeIdeal_differentIdeal ℤ ℚ K (𝓞 K),inv_inv]
  have hp : P ≠ 0 := spanSingleton_ne_zero_iff.mpr ne
  have low := norm_ge_one (mul_ne_zero (mul_ne_zero hp I.ne_zero) hd) h
  rw [map_mul,map_mul,absNorm_span_singleton,
    coeIdeal_absNorm,NumberField.absNorm_differentIdeal K] at low
  exact low

end AtgCheck.Transfer
