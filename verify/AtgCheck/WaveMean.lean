import AtgCheck.Walsh

/-! Orthogonal expansion and correlation in a translated low slice. -/
noncomputable section
namespace AtgCheck.Walsh
open Finset
open scoped BigOperators Classical
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def coeff (f : Bits I → ℝ) (b : Bits I) := 𝔼 x, f x * wave b x

theorem coeff_zero (f : Bits I → ℝ) : coeff f 0 = 𝔼 x, f x := by simp [coeff]

theorem resolution (x y : Bits I) :
    (∑ b, wave b x * wave b y) = if x=y then (Fintype.card (Bits I):ℝ) else 0 := by
  have e := inner x y
  simp_rw [comm x,comm y] at e
  rw [← Fintype.card_mul_expect,e]
  split <;> simp

theorem expand (f : Bits I → ℝ) (x : Bits I) : (∑ b, coeff f b * wave b x) = f x := by
  simp only [coeff,expect_mul,← expect_sum_comm,mul_assoc,← mul_sum,resolution]
  rw [Fintype.expect_eq_sum_div_card]
  simp [mul_ite]

theorem parseval (f g : Bits I → ℝ) :
    (∑ b, coeff f b * coeff g b) = 𝔼 x, f x * g x := by
  have h (b) : coeff f b * coeff g b = 𝔼 x, f x * (coeff g b * wave b x) := by
    rw [coeff,expect_mul]
    exact expect_congr rfl fun _ _ => by ring
  simp only [h,← expect_sum_comm,← mul_sum,expand]

theorem squares (f : Bits I → ℝ) :
    (∑ b, coeff f b ^ 2) = 𝔼 x, f x ^ 2 := by
  simp only [sq,parseval]

theorem slide (f : Bits I → ℝ) (x b : Bits I) :
    coeff (fun i => f (i+x)) b = coeff f b * wave b x := by
  rw [coeff,coeff,expect_mul]
  apply Fintype.expect_equiv (Equiv.addRight x)
  intro a
  change _ = f (a+x)*wave b (a+x)*wave b x
  rw [mul_assoc,← plus,add_assoc,twice,add_zero]

theorem correlation (f g : Bits I → ℝ) (x y : Bits I) :
    (𝔼 i, f (i+x)*g (i+y)) = ∑ b, coeff f b * coeff g b * wave b (x+y) := by
  rw [← parseval (fun j => f (j+x)) (fun j => g (j+y))]
  exact sum_congr rfl fun _ _ => by rw [slide,slide,plus];ring

theorem weighted (f g : Bits I → ℝ) (x y : J → Bits I) :
    (𝔼 j, 𝔼 i, f (i+x j)*g (i+y j)) =
      ∑ b, coeff f b * coeff g b * 𝔼 j, wave b (x j+y j) := by
  simp only [correlation,expect_sum_comm,mul_expect]

end AtgCheck.Walsh
