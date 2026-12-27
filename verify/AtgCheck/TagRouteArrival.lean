import AtgCheck.TagRouteStation

/-! Installing all catalyst ports on the actual permutation grid. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Traffic
open Motif
variable {Z : Type} {w m H L j : ℕ} {P : Params} {U : Rules} {D : Settings}
  {q : I → Atom} {p y r : Ledger I} {u v : I → ℕ}

def Dock.shift [Fintype J] {A : J → Scope I} {m m' : ℕ} {R b b' : ℝ}
    {F : Rules.Environment A q n m b R} (d : Dock F Z P) (h : m' = m) (e : b' = b) :
    Dock (A:=A) (q:=q) (n:=n) (R:=R) (B:=b') (size:=m')
      (by rw [h,e]; exact F) Z P := by
  subst m' b'
  exact d

namespace Station
open Neighborhood AtgCheck.Probe.Grid
variable {C : Type} (G : Grid C n N) [Fintype C] {d : ℕ}
  {f : Site C k → Site C k → Prop} {r : ℕ}


variable [NeZero k] [NeZero l]

def depot (P : Params) (U : Rules) (D : Settings) (u : (G.network k).bounded d)
    (z : Fintype.card (Site C k) ≤ (n:ℝ)*D.R)
    (r : U.r = width d (Grid.radius N l)) (b : U.b = labelBound P N)
    (pre : U.η ≤ D.δ/(2*N)) (post : U.η ≤ Tests.post P k N l D.δ) :
    Depot (deploy G P U D u z r b pre post) (C × Fin k) where
  plain := (dock G P l u z (fun _ _ => False)).shift r b
  probe s x := (dock G P l u z
    (G.extra ((G.layout k l P.radius.le).probesFor s x))).shift r b

end Station
end Traffic

end AtgCheck.TagRoute
