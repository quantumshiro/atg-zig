import AtgCheck.TagRouteLayer
import AtgCheck.StageDescentPrices

/-! Any finite tensor network of binary links and arbitrary local factors has real spectral cost at most the sum of link distances. In particular maps within one layer are free. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Space
open StageDescent TensorRate TensorRate.Copy
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

structure Network (L : Tensor.Layout F X) where
  Line : Type
  Gate : Type
  State : Type
  [lines : Fintype Line]
  [gates : Fintype Gate]
  [states : Fintype State]
  ends : Line → F × F
  point : Gate → F
  board : Tensor.Layout F State
  bit : X × State → Line → Fin 2 × Fin 2
  factor : Gate → X × State → ℝ
  positioned (i : Line) :
    (L.prod board).Local (Tensor.Layout.wire (ends i).1 (ends i).2 (Fin 2)) (fun a => bit a i)
  gate (i : Gate) : (L.prod board).At (point i) (factor i)

attribute [instance] Network.lines Network.gates Network.states

namespace Network
variable {L : Tensor.Layout F X} (A : Network L)

def run (x : X) := ∑ u, (∏ i, wire (Fin 2) ℝ (A.bit (x,u) i)) * ∏ j, A.factor j (x,u)
def length := ∑ i, dist (A.ends i).1 (A.ends i).2

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem restriction [Finite X] :
    (Frame.wires A.ends).Res (tensorObj L A.run) := by
  let E (i : A.Line) := Raw.edge ℝ (A.ends i).1 (A.ends i).2 (Fin 2)
  have map : (L.prod A.board).Local (Raw.pi E).lay A.bit :=
    fun _ _ _ e i => A.positioned i _ e
  have gates : (L.prod A.board).Pure (fun a => ∏ j, A.factor j a) :=
    Tensor.Layout.pure_prod (fun j _ => (A.gate j).pure)
  have h : (Raw.pi E).obj.Res (tensorObj L A.run) :=
    Obj.res_obj.mpr (Tensor.Layout.res_pull_contract (Raw.pi E).val map gates)
  rw [Raw.pi_obj] at h
  exact h

omit [InnerProductSpace ℝ F] in
theorem cost [Finite X] : Frame.cost L A.run A.length := by
  intro q
  refine Fits.res ?_ A.restriction
  apply Fits.prod
  intro i _
  change q.1.d _ _ ≤ _
  rw [q.2]

end Network
end Space

end AtgCheck.TagRoute
