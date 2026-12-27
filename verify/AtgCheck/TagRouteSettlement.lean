import AtgCheck.TagRouteLiveProgram

/-! Pay for the remaining open bits in an arbitrary real frame. All placement hypotheses concern the wire ledger, independently of tensor values or functionals. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Call
open TensorRate TensorRate.Copy StageDescent Digit
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {φ : Euc.Space k →ₗᵢ[ℝ] F} {axis : Z → Fin k}
  [Fintype Z] [Fintype J] [Fintype I]
  {g w m j r β : ℕ} {p : Substitution.Parameters}
  {S : Digit.Stage p (Fleet I J g w Z) l}

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
namespace History
variable (H : History axis m S) (D : S.Display β) (B : Budget p l)

def settled := ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (φ : Euc.Space k →ₗᵢ[ℝ] F) i h,
  B.M * ((H.row i h).paid + (H.row i h).cable.cost φ) ≤ (D.cost i h).cross / (B.den:ℝ)

lemma cost (φ : Euc.Space k →ₗᵢ[ℝ] F) (i : I) (h : S.Hist i) :
    Frame.cost (cell φ axis J g w) (Kernel.value (S.read i h))
      ((H.row i h).paid + (H.row i h).cable.cost φ) := by
  rw [H.correct]
  exact Kernel.price (H.price φ i h) ((H.row i h).cable.price φ)

lemma priceAt (ok : H.settled D B) (φ : Euc.Space k →ₗᵢ[ℝ] F)
    (z : D.Code) (i : I) (h : S.Hist i) :
    Frame.cost (cell φ axis J g w)
      (Kernel.value ((D.cells i).select (z i) h)) (B.cost (D.localRecord z i) / B.M) := by
  by_cases a : (D.cells i).record h = z i
  · have e : (D.localRecord z i).cross = (D.cost i h).cross := by
      rw [Digit.Stage.Display.localRecord,← a]
      exact congrArg Meter.cross (Meter.roundTrip _ (D.fits i h))
    have t : (D.cells i).select (z i) h = S.read i h := by
      funext x
      exact if_pos a
    rw [t,Budget.cost,e]
    intro q
    apply (H.cost φ i h q).mono
    rw [le_div_iff₀ (Nat.cast_pos.mpr B.radius),mul_comm]
    exact ok φ i h
  intro q ne
  exfalso
  apply ne
  rw [tensorObj_zero]
  funext x
  simp [Kernel.value,Cell.select,a]

end History
end Call

end AtgCheck.TagRoute
