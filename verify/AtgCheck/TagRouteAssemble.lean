import AtgCheck.TagRouteProtocol

/-! Physical placement, independent prices, and the exact exterior routing premise of §14 for the same full tagged process. -/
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

variable {cost B₀ c U : ℕ}

namespace Protocol
variable {H : History axis m S} {D : S.Display β} {B : Budget p l}
  (R : Protocol H D B cost B₀ c U)

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

include R in
theorem discarded (z : Output D B) (cheap : discard D B z)
    (φ : I → Euc.Space k →ₗᵢ[ℝ] F) (q : I → Spatial ℝ F)
    (nz : ∀ i, History.objects D axis φ z.val i ≠ 0) :
    ∑ i, (q i).1 (History.objects D axis φ z.val i) ≤
      2*↑(Fintype.card I * (Fintype.card J * Fintype.card Z) : ℕ) - U/(2*(B.M:ℝ)) := by
  rw [← R.radius,← R.volume]
  exact H.discarded D B R.settled φ q z.val R.stage.limited R.fee cheap nz

variable {win : Window}

def assembly (R : Protocol H D B cost B₀ win.c win.U)
    (E : Exterior win X (I → Row J Z g w)) : StageDescent.Layer X win :=
  D.layer E (f:=tensor) Call.unit R.run R.margin (publish D B) R.registered
    fun _ z => decide (discard D B z)

end Protocol
end Call

end AtgCheck.TagRoute
