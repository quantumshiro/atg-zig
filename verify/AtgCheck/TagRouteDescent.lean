import AtgCheck.TagRoutePrepared

/-! Turn physical rail restrictions into the objects charged by §14.
Descriptor counts, increments and the spectral price are derived from
the tagged program, not supplied as independent layer hypotheses. -/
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


variable [Finite X] {geo : Geometry} {L : Tensor.Layout F X} {par : Parameters} {i : ℕ}
  {hu : StageDescent.volume par.base i ≤ U}

structure Connection (D : S.Display β) (B : Budget p l)
    (axis : Z → Fin k) (L : Tensor.Layout F X) (geo : Geometry)
    (E U : ℕ) (z : Output D B) (x : X → ℝ) where
  rails : Splice geo E
  rebate : geo.η*rails.q*E ≤ U/(2*(B.M:ℝ))
  count : rails.pairs = Fintype.card I * (Fintype.card J * Fintype.card Z)
  φ : I → Euc.Space k →ₗᵢ[ℝ] F
  center : I → F
  Edge : Type
  [finite : Fintype Edge]
  edges : Edge → F × F
  build : (Frame.cells (History.objects D axis φ z.val) center * Frame.wires edges).Res
    (Obj.map (fun a => (geo.L₀*rails.q) • a) (tensorObj L x))
  distance : ∑ j, dist (edges j).1 (edges j).2 ≤ rails.length

def connect (r : Protocol H D B cost B₀ c U)
    {z : Output D B} {x : X → ℝ} (cheap : discard D B z)
    (wire : Connection D B axis L geo par.E U z x) :
    StageDescent.Wiring L geo par.E U x where
  s := wire.rails
  M := B.M
  enough := wire.rebate
  I := I
  J := wire.Edge
  fj := wire.finite
  objects := History.objects D axis wire.φ z.val
  center := wire.center
  edges := wire.edges
  build := wire.build
  pay q nz := by
    rw [wire.count]
    exact r.discarded z cheap wire.φ q nz
  distance := wire.distance

def descend (r : Protocol H D B cost B₀ par.c U)
    (E : Exterior (par.window i U hu) X (I → Row J Z g w))
    (top : U ≤ 2*StageDescent.volume par.base i)
    (desc : Fintype.card E.Desc * 2^(Fintype.card I * (4*(l+1)*β)) ≤ 2^par.d)
    (shift : l*(p.slope*p.mass) ≤ par.A*U)
    (links : ∀ d z, (r.assembly E).present d → discard D B z →
      Connection D B axis L geo par.E U z ((r.assembly E).group d z)) :
    StageDescent.Step L geo par i (r.assembly E).input (r.assembly E).next where
  U := U
  hu := hu
  hU := top
  layer := r.assembly E
  before := rfl
  after := rfl
  count := (Nat.mul_le_mul_left _ (descriptors (D:=D) (B:=B))).trans desc
  shifts _ z := (increment (D:=D) (B:=B) z).trans (Int.ofNat_le.mpr shift)
  wires d z h e := by
    have cheap : discard D B z := of_decide_eq_true e
    exact r.connect (par:=par) cheap (links d z h cheap)

end Protocol
end Call
end AtgCheck.TagRoute
