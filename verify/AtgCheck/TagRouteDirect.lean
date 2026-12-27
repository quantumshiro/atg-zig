import AtgCheck.TagRouteArrival

/-! Every outstanding demand has an explicit core path of the charged length. The two catalyst terminals of one account communicate by way of their column center. -/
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

namespace Station
open Neighborhood AtgCheck.Probe.Grid
variable {C : Type} (G : Grid C n N) [Fintype C] {d : ℕ}
  {f : Site C k → Site C k → Prop} {r : ℕ}


inductive Path (G : Grid C n N) : Site C k → Site C k → ℕ → ℕ → Prop
  | localWire (x : Site C k) : Path G x x 0 0
  | tie {x y : Site C k} : G.core x y .fixed → Path G x y 0 0
  | move {x y : Site C k} : G.core x y .move → Path G x y 1 0
  | radial {x y : Site C k} : G.core x y .radial → Path G x y 0 1
  | reverse {x y : Site C k} {a b : ℕ} : Path G x y a b → Path G y x a b
  | join {x y z : Site C k} {a b c d : ℕ} : Path G x y a b → Path G y z c d → Path G x z (a+c) (b+d)

omit [Fintype C] in
lemma costless {x y : C} (u : Layer k) (e : G.ties x y ∨ x=y) :
    Path G (x,u) (y,u) 0 0 := by
  rcases e with e|rfl
  · exact .tie ⟨e,rfl⟩
  exact .localWire _

omit [Fintype C] in
lemma center (z : C × Fin k) :
    Path G (positive z) (negative z) 0 2 :=
  Path.join (Path.reverse (Path.radial (x:=(z.1,none)) (y:=positive z) ⟨rfl,rfl,by simp [positive]⟩))
    (Path.radial (x:=(z.1,none)) (y:=negative z) ⟨rfl,rfl,by simp [negative]⟩)

omit [Fintype C] in
lemma signed (i : Tile n N) (u : Axis k) :
    Path G (G.src i,none) (G.dst i,some u) 1 1 :=
  Path.join (Path.move (x:=(G.src i,none)) (y:=(G.dst i,none)) ⟨⟨i,rfl,rfl⟩,rfl⟩)
    (Path.radial (x:=(G.dst i,none)) (y:=(G.dst i,some u)) ⟨rfl,rfl,by simp⟩)

omit [Fintype C] in
lemma data (i : Fin n) :
    Path G ((G.nodes i 0,none) : Site C k) (G.nodes i (Fin.last N),none) N 0 := by
  suffices ∀ j : Fin (N+1), Path G ((G.nodes i 0,none) : Site C k)
      (G.nodes i j,none) j.val 0 from this (Fin.last N)
  intro j
  induction j using Fin.induction with
  | zero => exact .localWire _
  | succ j ih =>
    have m : Path G ((G.src (i,j),none) : Site C k) (G.dst (i,j),none) 1 0 :=
      .move ⟨⟨(i,j),rfl,rfl⟩,rfl⟩
    exact ((ih.join (costless G none (G.start i j))).join m).join
      (costless G none (G.finish i j))

def moves : Item n N k → ℕ := Sum.elim (fun _ => N) (fun _ => 1)
def arms : Item n N k → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

omit [Fintype C] in
theorem direct (i : Item n N k) : Path G (G.pairs i).1 (G.pairs i).2 (moves i) (arms i) := by
  rcases i with i|⟨i,u⟩
  · exact data G i
  exact signed G i u

omit [Fintype C] in
lemma length (P : Params) (i : Item n N k) :
    Family.top P.atom i = P.M*arms i + moves i := by
  rcases i with _|_ <;> simp [Family.top,Params.atom,moves,arms]

end Station
end Traffic

end AtgCheck.TagRoute
