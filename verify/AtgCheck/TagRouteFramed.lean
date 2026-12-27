import AtgCheck.TagRouteCheap

/-! Build the §14 splice premise directly from every propagated patch. No value or spectral charge has to be supplied for a discarded contraction. -/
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

def framed [Finite X] [Fintype Y] {L : Tensor.Layout F X} {x : X → ℝ} {E U : ℕ}
    {geo : Geometry} (ok : H.settled D B)
    (hist : ∀ i, Fintype.card (S.Hist i) ≤ 2^n)
    (fee : Fintype.card I * (2*(k:ℝ)*n) ≤ p.U/(2*(B.M:ℝ)))
    (φ : I → Euc.Space k →ₗᵢ[ℝ] F) (z : D.Code) (cheap : B.discard (D.record z))
    (s : Splice geo E) (pairs : s.pairs = B.reserve) (volume : p.U = U)
    (enough : geo.η*s.q*E ≤ U/(2*(B.M:ℝ))) (center : I → F) (edges : Y → F × F)
    (build : (Frame.cells (objects D axis φ z) center * Frame.wires edges).Res
      (Obj.map (fun a => (geo.L₀*s.q) • a) (tensorObj L x)))
    (distance : ∑ j, dist (edges j).1 (edges j).2 ≤ s.length) : StageDescent.Wiring L geo E U x where
  s := s
  M := B.M
  enough := enough
  I := I
  J := Y
  objects := objects D axis φ z
  center := center
  edges := edges
  build := build
  pay q nz := by rw [pairs,← volume]; exact H.discarded D B ok φ q z hist fee cheap nz
  distance := distance

end History
end Call

end AtgCheck.TagRoute
