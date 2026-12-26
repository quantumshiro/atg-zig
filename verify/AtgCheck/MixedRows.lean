import AtgCheck.WaveMean

/-! The Fourier inequality for two low-coordinate rows under a
uniform choice from the common shear list. -/
noncomputable section
namespace AtgCheck.Walsh
open Finset
open scoped BigOperators Classical
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def mean (f : Bits I → ℝ) := 𝔼 i, f i
def area (f : Bits I → ℝ) := 𝔼 i, f i^2

theorem mix [Nonempty J] (f g : Bits I → ℝ) (x y : J → Bits I) {δ : ℝ}
    (hδ : 0≤δ) (low : ∀ b : Bits I, b≠0 → |𝔼 j, wave b (x j+y j)| ≤ δ) :
    |(𝔼 j, 𝔼 i, f (i+x j)*g (i+y j)) - mean f * mean g| ≤
      δ * (Real.sqrt (area f) * Real.sqrt (area g)) := by
  let e (b : Bits I) := 𝔼 j, wave b (x j+y j)
  have z : mean f * mean g =
      ∑ b : Bits I, if b=0 then coeff f b * coeff g b * e b else 0 := by
    simp [e,mean,coeff_zero]
  have bound (b) : |coeff f b * coeff g b * e b -
      (if b=0 then coeff f b * coeff g b * e b else 0)| ≤
      δ * (|coeff f b| * |coeff g b|) := by
    by_cases h : b=0
    · rw [if_pos h,sub_self,abs_zero];positivity
    rw [if_neg h,sub_zero,abs_mul,abs_mul,mul_comm δ]
    exact mul_le_mul_of_nonneg_left (low b h) (by positivity)
  have cs : (∑ b, |coeff f b| * |coeff g b|) ≤ Real.sqrt (area f) * Real.sqrt (area g) := by
    apply le_of_sq_le_sq _ (by positivity)
    have h := sum_mul_sq_le_sq_mul_sq univ (fun b => |coeff f b|) (fun b => |coeff g b|)
    rw [mul_pow,Real.sq_sqrt (show 0 ≤ area f from expect_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (show 0 ≤ area g from expect_nonneg fun _ _ => sq_nonneg _)]
    simpa only [sq_abs,squares,area] using h
  rw [weighted,z,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have b := sum_le_sum (s:=univ) (fun i _ => bound i)
  rw [← mul_sum] at b
  exact b.trans (mul_le_mul_of_nonneg_left cs hδ)

theorem mix_upper [Nonempty J] (f g : Bits I → ℝ) (x y : J → Bits I) {δ : ℝ}
    (hδ : 0≤δ) (low : ∀ b : Bits I, b≠0 → |𝔼 j, wave b (x j+y j)| ≤ δ) :
    (𝔼 j, 𝔼 i, f (i+x j)*g (i+y j)) ≤ mean f * mean g + δ/2*(area f+area g) := by
  have h : Real.sqrt (area f)*Real.sqrt (area g) ≤ (area f+area g)/2 := by
    have a := sq_nonneg (Real.sqrt (area f)-Real.sqrt (area g))
    rw [sub_sq,Real.sq_sqrt (show 0 ≤ area f from expect_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (show 0 ≤ area g from expect_nonneg fun _ _ => sq_nonneg _)] at a
    linarith
  linarith [(abs_le.mp (mix f g x y hδ low)).2,mul_le_mul_of_nonneg_left h hδ]

end AtgCheck.Walsh
