import AtgCheck.TagRouteFusion

/-! Even before public truncation, each ordered-word fiber factors exactly. The global totals on both masks and on the exponent are sums of the cell totals. -/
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

namespace Fusion
variable [Fintype I] (F : Fusion p I)

lemma fiber (h : F.Codes) (x : F.Pins) :
    F.all.weight (F.code h) (F.ports x) =
      ∏ i, (F.unit i).weight (h i) (x i) := by
  simp only [Blocks.weight,Blocks.fiber,sum_filter]
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv F.join _ _ fun w => ?_
  rw [F.hist,F.data,Fintype.prod_ite_zero]
  by_cases t : ∀ i, (F.unit i).hist (w i) = h i
  · rw [if_pos t,if_pos (congrArg F.code (funext t))]
  rw [if_neg t,if_neg (fun a => t (congrFun (F.code.injective a)))]

lemma lows (h : F.Codes) :
    F.all.low (F.code h) = ∑ i, (F.unit i).low (h i) :=
  F.group h fun i j => ((F.unit i).label j).low

lemma highs (h : F.Codes) :
    F.all.high (F.code h) = ∑ i, (F.unit i).high (h i) :=
  F.group h fun i j => ((F.unit i).label j).high

lemma shifts (h : F.Codes) :
    F.all.shift (F.code h) = ∑ i, (F.unit i).shift (h i) :=
  F.group h fun i j => ((F.unit i).label j).shift

end Fusion
end Digit

end AtgCheck.TagRoute
