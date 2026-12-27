import AtgCheck.PlatformSplice

/-! A single signed call at a prescribed height. One tagged program
and one public display serve all nonrail inputs. The patch does not
depend on which discarded output was selected. -/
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

variable {A : Type} {geo : Geometry} {L : Tensor.Layout F X}
  {par : StageDescent.Parameters} {i : ℕ} {before after : A → X → ℝ}

structure Invocation (k g w : ℕ) (L : Tensor.Layout F X) (geo : Geometry)
    (par : StageDescent.Parameters) (i : ℕ) (before after : A → X → ℝ) where
  Cells : Type
  Jobs : Type
  Pins : Type
  [cells : Fintype Cells]
  [jobs : Fintype Jobs]
  [pins : Fintype Pins]
  axis : Pins → Fin k
  depth : ℕ
  memory : ℕ
  β : ℕ
  cost : ℕ
  buffers : ℕ
  U : ℕ
  low : StageDescent.volume par.base i ≤ U
  high : U ≤ 2 * StageDescent.volume par.base i
  spec : Substitution.Parameters
  stage : Digit.Stage spec (Fleet Cells Jobs g w Pins) depth
  history : History axis memory stage
  display : stage.Display β
  budget : Budget spec depth
  runs : Protocol history display budget cost buffers par.c U
  exterior : A → Exterior (par.window i U low) X (Cells → Row Jobs Pins g w)
  start : ∀ a, before a = (runs.assembly (exterior a)).input
  finish : ∀ a, after a = (runs.assembly (exterior a)).next
  descriptors : ∀ a, Fintype.card (exterior a).Desc *
    2^(Fintype.card Cells * (4*(depth+1)*β)) ≤ 2^par.d
  shift : depth*(spec.slope*spec.mass) ≤ par.A*U
  patch : ∀ a d, (runs.assembly (exterior a)).present d →
    Patch (exterior a) d axis L geo par.E
  credit : ∀ a d h, geo.η*(patch a d h).splice.q*par.E ≤ U/(2*(budget.M:ℝ))
  pairs : ∀ a d h, (patch a d h).splice.pairs = budget.reserve

attribute [instance] Invocation.cells Invocation.jobs Invocation.pins

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Finite X]

def Invocation.step (r : Invocation k g w L geo par i before after) (a : A) :
    StageDescent.Step L geo par i (before a) (after a) := by
  rw [r.start,r.finish]
  exact r.runs.descend (par:=par) (i:=i) (hu:=r.low) (r.exterior a) r.high
    (r.descriptors a) r.shift (fun d z keep _ =>
      (r.patch a d keep).connect r.runs z (r.credit a d keep) (r.pairs a d keep))

end Protocol
end Call
end AtgCheck.TagRoute
