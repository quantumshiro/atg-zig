import AtgCheck.FeedbackMap

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! Truncate the compressed exponent only after taking the exterior
sum. The low tail is bounded using unsigned paths, even if terms with
the same exponent cancel. -/

namespace Trim

def keep (E : ℕ) (j : ℤ) := -(30*E:ℤ) ≤ j ∧ j < (20*E:ℤ)

variable {I : Type} [Fintype I] {E : ℕ} {j : I → ℤ} {v : I → ℝ}

def full (j : I → ℤ) (v : I → ℝ) := ∑ i, (2:ℝ)^(j i) * v i
def short (E : ℕ) (j : I → ℤ) (v : I → ℝ) :=
  ∑ i ∈ univ.filter (keep E ∘ j), (2:ℝ)^(j i) * v i

def high (E : ℕ) (j : I → ℤ) (v : I → ℝ) (i : I) :=
  if (20*E:ℤ) ≤ j i then (2:ℝ)^(j i)*v i else 0

def low (E : ℕ) (j : I → ℤ) (v : I → ℝ) (i : I) :=
  if j i < -(30*E:ℤ) then (2:ℝ)^(j i)*v i else 0

theorem split (E : ℕ) (j : I → ℤ) (v : I → ℝ) :
    full j v - short E j v - ∑ i, high E j v i = ∑ i, low E j v i := by
  rw [full,short,sum_filter,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (20*E:ℤ) ≤ j i
  · simp [high,h,low,keep,not_lt.mpr h,show ¬j i < -(30*E:ℤ) by omega]
  by_cases k : j i < -(30*E:ℤ)
  · simp [high,h,low,keep,k,not_le.mpr k]
  simp [high,h,low,keep,k,lt_of_not_ge h,le_of_not_gt k]

theorem integer (integral : ∀ i, Grid 2 0 (v i)) : Grid 2 (20*E:ℕ) (∑ i, high E j v i) := by
  apply Grid.sum
  intro i _
  rw [high]
  split
  next h =>
    have a : Grid 2 (j i) ((2:ℝ)^(j i)) := by
      simpa using Grid.zpow (K:=ℝ) (d:=2) (a:=j i)
    exact (a.mul (integral i) AtgCheck.Rail.radix).weaken AtgCheck.Rail.radix (by omega)
  exact Grid.zero

theorem small (paths : ∑ i, ‖v i‖ ≤ (2:ℝ)^(9*E)) :
    ‖∑ i, low E j v i‖ ≤ ((2:ℝ)^(21*E))⁻¹ := by
  have k (i) (_ : i ∈ univ) : ‖low E j v i‖ ≤ ((2:ℝ)^(30*E))⁻¹ * ‖v i‖ := by
    rw [low]
    split
    next h =>
      rw [norm_mul,norm_zpow,show ‖(2:ℝ)‖ = 2 by norm_num,
        ←zpow_natCast (2:ℝ) (30*E),←zpow_neg]
      exact mul_le_mul_of_nonneg_right
        (zpow_le_zpow_right₀ (by norm_num) (by omega)) (norm_nonneg _)
    rw [norm_zero]
    positivity
  apply (norm_sum_le_of_le _ k).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left paths (by positivity : (0:ℝ) ≤ (2^(30*E))⁻¹)).trans
  rw [show 30*E = 9*E+21*E by omega,pow_add]
  exact le_of_eq (by field_simp)

theorem bound (integral : ∀ i, Grid 2 0 (v i)) (paths : ∑ i, ‖v i‖ ≤ (2:ℝ)^(9*E)) :
    Close (20*E) (21*E) (full j v) (short E j v) :=
  ⟨_,integer integral,by rw [split]; exact small paths⟩

theorem compare {x : ℝ} (pos : 0 < E) (integral : ∀ i, Grid 2 0 (v i))
    (paths : ∑ i, ‖v i‖ ≤ (2:ℝ)^(9*E)) (h : Close (20*E) (20*E) x (full j v)) :
    Close (20*E) (19*E) (short E j v) x :=
  ((h.weaken le_rfl (show 19*E+1 ≤ 20*E by omega)).triangle
    ((bound integral paths).weaken le_rfl (by omega))).symm

end Trim
end AtgCheck.Feedback
