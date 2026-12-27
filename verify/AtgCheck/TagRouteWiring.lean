import AtgCheck.TagRouteDiscard
import AtgCheck.StageDescentChain

/-! Build the §14 splice package with the discarded-cell price proof already discharged. Only the exterior rail geometry and its local wiring remain inputs. -/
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
variable {p : Substitution.Parameters}

namespace Stage.Display
variable [Fintype I] {Y : I → Type} {S : Stage p Y l} {b : ℕ} (D : S.Display b)

open TensorRate TensorRate.Copy StageDescent
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [∀ i, Finite (Y i)] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def wiring [Finite X] [Fintype J] {L : Tensor.Layout F X} {x : X → ℝ} {E U : ℕ}
    {g : Geometry} (B : Budget p l)
    (hist : ∀ i, Fintype.card (S.Hist i) ≤ 2^n)
    (fee : Fintype.card I * (2*(k:ℝ)*n) ≤ p.U/(2*(B.M:ℝ)))
    (z : D.Code) (cheap : B.discard (D.record z))
    (A : ∀ i, D.Placement F k B.M B.den i)
    (s : Splice g E) (pairs : s.pairs = B.reserve) (volume : p.U = U)
    (enough : g.η*s.q*E ≤ U/(2*(B.M:ℝ))) (center : I → F) (edges : J → F × F)
    (build : (Frame.cells (D.objects B A z) center * Frame.wires edges).Res
      (Obj.map (fun a => (g.L₀*s.q) • a) (tensorObj L x)))
    (distance : ∑ j, dist (edges j).1 (edges j).2 ≤ s.length) : StageDescent.Wiring L g E U x where
  s := s
  M := B.M
  enough := enough
  I := I
  J := J
  objects := D.objects B A z
  center := center
  edges := edges
  build := build
  pay q nz := by rw [pairs,← volume]; exact D.discarded B hist fee z cheap A q nz
  distance := distance

end Stage.Display
end Digit

end AtgCheck.TagRoute
