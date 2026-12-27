import AtgCheck.TagRouteBroadcast

/-! The finite scope families for arbitrary layered permutations. All tested probe layouts have the same support bound, including after an installation changes the failed set. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Neighborhood
variable {C : Type} {P : Params} {M R : ℝ} {d : ℕ} (G : Grid C n N)
open AtgCheck.Probe.Grid

variable [Fintype C] [NeZero k]

def environment (P : Params) (u : (G.network k).bounded d)
    (z : Fintype.card (Site C k) ≤ (n:ℝ)*R) (l : ℕ) (f : Site C k → Site C k → Prop) :
    Rules.Environment
      (fun x => (G.network k).scope x (Grid.radius N l) f P.M P.radius.le)
      P.atom n (width d (Grid.radius N l)) (labelBound P N) R where
  extent x := (G.network k).around x (Grid.radius N l)
  endAt i := ((G.network k).pair i).1
  touch _ _ e := touches _ _ _ _ e
  span _ := span u _ _
  overlap _ := overlap u _ _
  count := z
  local_bounds x := local_bounds G P u x l f

variable [NeZero l]

def deploy (P : Params) (U : Rules) (D : Settings) (u : (G.network k).bounded d)
    (z : Fintype.card (Site C k) ≤ (n:ℝ)*D.R)
    (r : U.r = width d (Grid.radius N l)) (b : U.b = labelBound P N)
    (pre : U.η ≤ D.δ/(2*N)) (post : U.η ≤ Tests.post P k N l D.δ) :
    Rules.ScopeFamily (G.layout k l P.radius.le) U D where
  plain := by
    rw [r,b]
    exact environment G P u z l (fun _ _ => False)
  probe s x := by
    rw [r,b]
    exact environment G P u z l (G.extra ((G.layout k l P.radius.le).probesFor s x))
  pre := pre
  post := post

end Neighborhood

end AtgCheck.TagRoute
