import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AtgCheck
variable {B J : Type} [Fintype B] [Fintype J]

/-- A vector of local label differences and the corresponding difference
of squares. J indexes the readers other than the distinguished first one. -/
def deltaSum (w : ℤ) (v : J → ℤ) := ∑ j, (v j - w)
def deltaSquare (w : ℤ) (v : J → ℤ) := ∑ j, (v j ^ 2 - w ^ 2)

/-- Integer map on the consistent support, §7.1. One linear constraint
per block, then just two constraints shared by all blocks. -/
theorem copy_iff (g x w : B → ℤ) (v : B → J → ℤ) :
    ((∀ b, g b = x b + deltaSum (w b) (v b)) ∧
      (∑ b, (g b ^ 2 - x b ^ 2 - 2*x b*deltaSum (w b) (v b))) = 0 ∧
      (∑ b, deltaSquare (w b) (v b)) = 0) ↔
    ((∀ b, g b = x b) ∧ (∀ b j, v b j = w b)) := by
  constructor
  · rintro ⟨h, h₁, h₂⟩
    have hf (b : B) : g b ^ 2 - x b ^ 2 - 2*x b*deltaSum (w b) (v b) =
        (g b - x b)^2 := by rw [h b]; ring
    simp_rw [hf] at h₁
    have hg (b : B) : g b = x b := by
      have he := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (g b - x b))).mp h₁
        b (Finset.mem_univ b)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
    have hd (b : B) : deltaSum (w b) (v b) = 0 := by linarith [hg b, h b]
    have hs (b : B) : deltaSquare (w b) (v b) = ∑ j, (v b j - w b)^2 := by
      calc
        _ = deltaSquare (w b) (v b) - 2*w b*deltaSum (w b) (v b) := by rw [hd, mul_zero, sub_zero]
        _ = _ := by
          unfold deltaSquare deltaSum
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
    simp_rw [hs] at h₂
    refine ⟨hg, fun b j => ?_⟩
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (v b j - w b)))).mp
      h₂ b (Finset.mem_univ b)
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v b j - w b))).mp
      hrow j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  · rintro ⟨hg,hv⟩
    simp [deltaSum, deltaSquare, hg, hv]

end AtgCheck
