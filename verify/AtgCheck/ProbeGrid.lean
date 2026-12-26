import AtgCheck.ProbeWindow
import AtgCheck.ProbePositions
import AtgCheck.ProbeModel

/-! An actual layered graph for the routing layout of Figure 4. Columns, horizontal identifications, sampler joins, ties to external terms and catalyst equalities are kept as separate constraints. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {n N l : ℕ}

structure Grid (C : Type) (n N : ℕ) where
  board : Board (Tile n N)
  src : Tile n N → C
  dst : Tile n N → C
  nodes : Fin n → Fin (N+1) → C
  inputs : Function.Injective src
  outputs : Function.Injective dst
  first : Function.Injective (fun i => nodes i 0)
  last : Function.Injective (fun i => nodes i (Fin.last N))
  ties : C → C → Prop
  start (i : Fin n) (j : Fin N) : ties (nodes i j.castSucc) (src (i,j)) ∨
    nodes i j.castSucc = src (i,j)
  finish (i : Fin n) (j : Fin N) : ties (dst (i,j)) (nodes i j.succ) ∨
    dst (i,j) = nodes i j.succ
  join (x y) : board.edge x y → ties (dst x) (src y)

namespace Grid
variable (g : Grid C n N)

abbrev Site (C : Type) (k : ℕ) := C × Layer k

def core (x y : Site C k) : Kind → Prop
  | .fixed => g.ties x.1 y.1 ∧ x.2=y.2
  | .move => (∃ i, x.1 = g.src i ∧ y.1 = g.dst i) ∧ x.2=y.2
  | .radial => x.1=y.1 ∧ x.2=none ∧ y.2 ≠ none
  | .diagonal => x.1=y.1 ∧ ∃ i j, x.2 = some i ∧ y.2 = some j ∧ i.2 ≠ j.2

def pairs : Item n N k → Site C k × Site C k
  | .inl i => ((g.nodes i 0,none),(g.nodes i (Fin.last N),none))
  | .inr (i,u) => ((g.src i,none),(g.dst i,some u))

def network (k : ℕ) : Network (Site C k) (Item n N k) where
  link := g.core
  pair := g.pairs
  catalyst x y := x.1=y.1 ∧ ∃ i, x.2=some (true,i) ∧ y.2=some (false,i)

def along (k : ℕ) (w : Fin l → Tile n N) (z : Fin (l+1) → C)
    (f : ∀ i, g.ties (z i.castSucc) (g.src (w i)) ∨ z i.castSucc = g.src (w i))
    (h : ∀ i, g.ties (g.dst (w i)) (z i.succ) ∨ g.dst (w i) = z i.succ) :
    Walk (g.network k) w where
  path := ⟨fun i u => (z i,u),fun i u => (g.src (w i),u),fun i u => (g.dst (w i),u)⟩
  arm _ _ := ⟨rfl,rfl,by simp⟩
  catalyst _ i := ⟨rfl,i,rfl,rfl⟩
  cross _ u v e := ⟨rfl,u,v,rfl,rfl,e⟩
  start i u := (f i).imp (fun e => ⟨e,rfl⟩) (fun e => congrArg (fun x => (x,u)) e)
  finish i u := (h i).imp (fun e => ⟨e,rfl⟩) (fun e => congrArg (fun x => (x,u)) e)
  tile i _ := ⟨⟨w i,rfl,rfl⟩,rfl⟩
  read _ _ := rfl

def packet (k : ℕ) (i : Fin n) :
    Walk (g.network k) (fun j : Fin N => (i,j)) :=
  g.along _ _ (g.nodes i) (g.start i) (g.finish i)

variable [NeZero l]

def chainNodes (w : Chain (Tile n N) l) : Fin (l+1) → C :=
  Fin.cons (g.src (w 0)) (fun i => g.dst (w i))

lemma joins {w : Chain (Tile n N) l} (h : Linked g.board.edge w) (i : Fin l) :
    g.ties (g.chainNodes w i.castSucc) (g.src (w i)) ∨ g.chainNodes w i.castSucc = g.src (w i) := by
  by_cases e : i = 0
  · subst i
    exact Or.inr rfl
  let j : Fin l := ⟨i.val-1,by omega⟩
  have m : i.val ≠ 0 := fun t => e (Fin.ext t)
  have ji : j.val+1=i.val := by dsimp [j];omega
  have ij : i.castSucc=j.succ := Fin.ext ji.symm
  rw [ij,chainNodes,Fin.cons_succ]
  exact Or.inl (g.join _ _ (h j i ji))

def chain (k : ℕ) (w : Chain (Tile n N) l) (h : Linked g.board.edge w) :
    Walk (g.network k) w :=
  g.along _ _ (g.chainNodes w) (g.joins h) (fun _ => Or.inr (by simp [chainNodes]))

def extra (S : Finset (Chain (Tile n N) l)) (x y : Site C k) :=
  ∃ w ∈ S, x = (g.src (w 0),none) ∧ y = (g.chainNodes w (Fin.last l),none)

def radius (N l : ℕ) := 3*(N+l)+1

variable [Fintype C]

def layout (k l : ℕ) [NeZero l] (m : 0 ≤ M) : Layout M n N k l where
  board := g.board
  Root := Site C k
  core x := (g.network k).scope x (radius N l) (fun _ _ => False) M m
  tested S x := (g.network k).scope x (radius N l) (g.extra S) M m
  data := by
    let r : Fin n ↪ Site C k := ⟨fun i => (g.packet k i).root,
      fun _ _ h => g.first (congrArg Prod.fst h)⟩
    exact ⟨r,fun i => Walk.data _ m i (g.packet k i) (by unfold radius;omega) rfl⟩
  probes S h := by
    let r : Tile n N ↪ Site C k := ⟨fun i => (g.src i,none),
      fun _ _ h => g.inputs (congrArg Prod.fst h)⟩
    exact ⟨r,fun w hw => Walk.probe (g.extra S) m w (g.chain k w (h.2 w hw).1)
      (r:=radius N l) (by unfold radius;omega) ⟨w,hw,rfl,rfl⟩⟩

end Grid

end AtgCheck.Probe
