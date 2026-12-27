import AtgCheck.TagRouteBill

/-! The discarded class in Lemma 13.1. Different cells may use different unit frames and independent ordinary real spatial prices. The conclusion has the exact slack needed by StageDescent.Wiring.pay. -/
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

open TensorRate TensorRate.Copy
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [∀ i, Finite (Y i)] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def objects (B : Budget p l) (A : ∀ i, D.Placement F k B.M B.den i) (z : D.Code) :=
  fun i => tensorObj (A i).L (fun x => (D.tensor z i x:ℝ))

theorem discarded (B : Budget p l)
    (hist : ∀ i, Fintype.card (S.Hist i) ≤ 2^n)
    (fee : Fintype.card I * (2*(k:ℝ)*n) ≤ p.U/(2*(B.M:ℝ)))
    (z : D.Code) (cheap : B.discard (D.record z))
    (A : ∀ i, D.Placement F k B.M B.den i) (q : I → Spatial ℝ F)
    (nz : ∀ i, D.objects B A z i ≠ 0) :
    ∑ i, (q i).1 (D.objects B A z i) ≤ 2*B.reserve - p.U/(2*(B.M:ℝ)) := by
  refine B.bill (D.localRecord z) _ _ ?_ cheap fee
  intro i
  exact (A i).costTotal (Nat.cast_pos.mpr B.radius) z (hist i) (q i) (nz i)

end Stage.Display
end Digit

end AtgCheck.TagRoute
