import AtgCheck.TagRouteSocket

/-! The global charged path sum factors into cell outputs indexed only by their new histograms. Free cut indices remain internal sums. -/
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

namespace Batch
variable [Fintype I] {Y : I → Type} (B : Batch p Y)

lemma term (a : B.Cut) (j : ℤ) (x : ∀ i, Y i) :
    (B.sign a x:ℚ) * (B.path j a x).kept =
      ∑ h : B.Order, B.fusion.scale j h *
      ∏ i, ((B.socket i).terms (h i) (a i) (x i):ℚ) := by
  rw [path,B.fusion.retained,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  simp only [sign,Int.cast_prod,Socket.terms,Int.cast_mul,prod_mul_distrib]
  rw [mul_left_comm]
  rfl

theorem retained (j : ℤ) (x : ∀ i, Y i) :
    (∑ a, (B.sign a x:ℚ) * (B.path j a x).kept) =
      ∑ h : B.Order, B.fusion.scale j h *
        ∏ i, ((B.socket i).after (h i) (x i):ℚ) := by
  simp only [B.term,Socket.after,Int.cast_sum,Fintype.prod_sum,mul_sum]
  rw [sum_comm]

end Batch
end Digit

end AtgCheck.TagRoute
