import AtgCheck.TagRouteContract

/-! Summing all orders in one histogram. A length-d code bounds the number of branches and adds at most 2kd to the normalized terminal price. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Kernel
open TensorRate TensorRate.Copy StageDescent
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {L : Tensor.Layout F X} {A : Tensor.Layout F Y} {B : Tensor.Layout F Z}
  {m : ℕ}

variable [Fintype J]

lemma collect [Fintype Y] (a : Fintype.card J ≤ 2^n) {f : J → Table X Y}
    (h : ∀ j, mass (f j) m) : mass (∑ j, f j) (n+m) := by
  intro i
  simp only [Finset.sum_apply,Int.cast_sum,pow_add]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..).trans ?_
  rw [sum_comm]
  have e := sum_le_card_nsmul univ _ _ fun j _ => h j i
  rw [card_univ,nsmul_eq_mul] at e
  exact e.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast a) (by positivity))

variable [Finite X] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

lemma sum (φ : Euc.Space k →ₗᵢ[ℝ] F) (s : L.supp ⊆ Space.terminals φ)
    (a : Fintype.card J ≤ 2^n) {f : J → X → ℤ} (h : ∀ j, Frame.cost L (value (f j)) u) :
    Frame.cost L (value (∑ j, f j)) (u+2*k*n) := by
  have law := Frame.laws s
  rw [show value (∑ j, f j) = ∑ j, value (f j) by
    funext x; simp [value,Finset.sum_apply]]
  cases isEmpty_or_nonempty J with
  | inl h =>
    rw [Fintype.sum_empty]
    exact law.zero _
  | inr hJ =>
    apply law.mono (law.sum h)
    have b : Real.logb 2 (Fintype.card J) ≤ (n : ℝ) := by
      have t := Real.logb_le_logb_of_le (show (1:ℝ) < 2 by norm_num)
        (show 0 < (Fintype.card J:ℝ) by positivity)
        (show (Fintype.card J:ℝ) ≤ 2^n by exact_mod_cast a)
      simpa [Real.logb_pow] using t
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left b law.nonneg).trans
      (mul_le_mul_of_nonneg_right (Space.uniform φ) (by positivity)))

end Kernel

end AtgCheck.TagRoute
