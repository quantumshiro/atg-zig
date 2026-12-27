import AtgCheck.TagRoutePlacement

/-! Pay once for the logarithm of the number of local histories, including addresses. The larger internal ordered-word sum has already been charged as wires. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Digit
open Templates Substitution
variable {p : Parameters}

namespace Stage.Display
variable [Fintype I] {Y : I → Type} {S : Stage p Y l} {b : ℕ} (D : S.Display b)

open TensorRate TensorRate.Copy StageDescent
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {M den : ℝ} {i : I}

namespace Placement
variable {D} (A : D.Placement F k M den i)
  [Finite (Y i)] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem costTotal (m : 0 < M) (z : D.Code) (count : Fintype.card (S.Hist i) ≤ 2^n) :
    Frame.cost A.L (fun x => (D.tensor z i x:ℝ)) (rate D i M den z + 2*k*n) := by
  have law := Frame.laws (X:=Y i) A.external
  have eq : (fun x => (D.tensor z i x:ℝ)) = ∑ h : S.Hist i, gates D i z h := by
    funext x
    simp only [tensor,Cell.total,Int.cast_sum,Finset.sum_apply,gates]
    rfl
  rw [eq]
  cases isEmpty_or_nonempty (S.Hist i) with
  | inl h =>
    rw [Fintype.sum_empty]
    exact law.zero _
  | inr h =>
    apply law.mono (law.sum (A.costAt m z))
    have bound : Real.logb 2 (Fintype.card (S.Hist i)) ≤ (n : ℝ) := by
      have t := Real.logb_le_logb_of_le (show (1:ℝ) < 2 by norm_num)
        (show 0 < (Fintype.card (S.Hist i):ℝ) by positivity)
        (show (Fintype.card (S.Hist i):ℝ) ≤ 2^n by exact_mod_cast count)
      simpa [Real.logb_pow] using t
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left bound law.nonneg).trans
      (mul_le_mul_of_nonneg_right (Space.uniform A.frame) (by positivity)))

end Placement
end Stage.Display
end Digit

end AtgCheck.TagRoute
