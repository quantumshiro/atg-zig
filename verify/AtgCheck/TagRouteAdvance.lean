import AtgCheck.TagRouteAppend

/-! Appending local records commutes with the global sum. The scalar extracted after appending is precisely the current masked substitution scalar. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Meter
variable [Fintype I]

lemma distribute (R : I → Meter l) (j : I → ℤ) (u v : I → ℕ) :
    join (fun i => (R i).append (j i) (u i) (v i)) =
    (join R).append (∑ i, j i) (∑ i, u i) (∑ i, v i) := by
  simp only [join,append]
  congr 1 <;> ext i <;> induction i using Fin.lastCases <;> simp

end Meter

namespace Digit
open Templates Substitution
variable {p : Parameters}

namespace Batch
variable [Fintype I] {Y : I → Type} (B : Batch p Y)

def next (R : I → Meter l) (h : B.Order) (i : I) :=
  (R i).append ((B.socket i).op.shift (h i).val) ((B.socket i).op.low (h i).val)
    ((B.socket i).op.high (h i).val)

lemma level (R : I → Meter l) (h : B.Order)
    (ok : (Meter.join R).bounded p) :
    (Meter.join (B.next R h)).bounded p := by
  unfold next
  rw [Meter.distribute]
  exact Meter.bounded_append _ _ _ _ ok (B.fusion.change h)

lemma scalar (R : I → Meter l) (h : B.Order) :
    (Meter.join (B.next R h)).scalar p =
    if (Meter.join R).accepts p then B.fusion.scale (Meter.join R).exponent h else 0 := by
  unfold next
  rw [Meter.distribute,Meter.scalar,Meter.exponent_append,Meter.accept_append]
  by_cases a : (Meter.join R).accepts p
  · rw [if_pos a, and_iff_right a]
    exact rfl
  simp [a]

end Batch
end Digit

end AtgCheck.TagRoute
