import AtgCheck.TagRouteSettlement

/-! The slack for discarded histories using independent Euclidean frames and independent spectral prices. Each tensor is the actual integer contraction at this public record. -/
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

variable (ok : H.settled D B)

def objects (axis : Z → Fin k) (φ : I → Euc.Space k →ₗᵢ[ℝ] F) (z : D.Code) :=
  fun i => tensorObj (cell (φ i) axis J g w) (Kernel.value (D.tensor z i))

include ok

lemma priceTotal (φ : Euc.Space k →ₗᵢ[ℝ] F) (z : D.Code) (i : I)
    (cnt : Fintype.card (S.Hist i) ≤ 2^n) :
    Frame.cost (cell φ axis J g w) (Kernel.value (D.tensor z i))
      (B.cost (D.localRecord z i) / B.M + 2*k*n) := by
  have e : D.tensor z i = ∑ h : S.Hist i, (D.cells i).select (z i) h := by
    funext x
    exact (Finset.sum_apply (x : (D.cells i).Pane) univ
      (fun h : (D.cells i).History => (D.cells i).select (z i) h)).symm
  rw [e]
  exact Kernel.sum φ (support φ axis J g w) cnt (H.priceAt D B ok φ z i)

theorem discarded (φ : I → Euc.Space k →ₗᵢ[ℝ] F)
    (q : I → Spatial ℝ F) (z : D.Code)
    (cnt : ∀ i, Fintype.card (S.Hist i) ≤ 2^n)
    (fee : Fintype.card I * (2*(k:ℝ)*n) ≤ p.U/(2*(B.M:ℝ)))
    (cheap : B.discard (D.record z))
    (nz : ∀ i, objects D axis φ z i ≠ 0) :
    ∑ i, (q i).1 (objects D axis φ z i) ≤ 2*B.reserve - p.U/(2*(B.M:ℝ)) :=
  B.bill (D.localRecord z) _ _ (fun i =>
    H.priceTotal D B ok (φ i) z i (cnt i) (q i) (nz i)) cheap fee

end History
end Call

end AtgCheck.TagRoute
