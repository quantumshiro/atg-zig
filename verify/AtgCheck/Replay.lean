import AtgCheck.Finite
import Mathlib.Data.Matrix.Mul

namespace AtgCheck
open OAI.NumberTheory.Transcendence Tensor.Robust
open scoped BigOperators

/-- Discarded errors telescope across every stage, including an empty chain. -/
theorem stage_sum {A : Type} [AddCommGroup A] (x g l : ℕ → A) (n : ℕ)
    (step : ∀ i < n, x i = x (i+1) + g i + l i) :
    x 0 = x n + (∑ i ∈ Finset.range n, g i) + ∑ i ∈ Finset.range n, l i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      ih (fun i hi => step i (by omega)), step n (by omega)]
    abel

theorem replay_divisible (g : ℕ → ℂ) (n : ℕ) (q : ℤ)
    (h : ∀ i < n, DivBy (g i) q) : DivBy (∑ i ∈ Finset.range n, g i) q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

section Paths
variable {R I M O : Type} [CommSemiring R] [Fintype M]

def slices (a : Matrix M I R) : List (Matrix M M R) → Matrix M I R
  | [] => a
  | b :: bs => b * slices a bs

def weight (a : Matrix M I R) : List (Matrix M M R) → M → I → R
  | [], j, i => a j i
  | b :: bs, j, i => ∑ k, b j k * weight a bs k i

/-- Matrices include the projection to each specified output letter.
The list starts at the output end. The statement includes empty phases. -/
theorem slice_paths (a : Matrix M I R) (z : Matrix O M R)
    (bs : List (Matrix M M R)) (j : O) (i : I) :
    (z * slices a bs) j i = ∑ k, z j k * weight a bs k i := by
  have aux : ∀ (cs : List (Matrix M M R)) (k : M), slices a cs k i = weight a cs k i := by
    intro cs
    induction cs with
    | nil => exact fun _ => rfl
    | cons b cs ih =>
      intro k
      simp only [slices, Matrix.mul_apply, weight, ih]
  simp only [Matrix.mul_apply, aux]
end Paths
end AtgCheck
