import AtgCheck.ProbeLocal

/-! One radius covers all the columns on the chosen path, independent of M. Reachability counts hops and includes every fixed identification. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {n N l r : ℕ}

structure Walk (B : Network X (Item n N k)) (w : Fin l → Tile n N) where
  path : Track X k l
  arm (j : Fin (l+1)) (u : Axis k) : B.link (path.node j none) (path.node j (some u)) .radial
  catalyst (j : Fin (l+1)) (i : Fin k) :
    B.catalyst (path.node j (some (true,i))) (path.node j (some (false,i)))
  cross (j : Fin (l+1)) (u v : Axis k) : u.2 ≠ v.2 →
    B.link (path.node j (some u)) (path.node j (some v)) .diagonal
  start (i : Fin l) (u : Layer k) :
    B.link (path.node i.castSucc u) (path.src i u) .fixed ∨ path.node i.castSucc u = path.src i u
  finish (i : Fin l) (u : Layer k) :
    B.link (path.dst i u) (path.node i.succ u) .fixed ∨ path.dst i u = path.node i.succ u
  tile (i : Fin l) (u : Layer k) : B.link (path.src i u) (path.dst i u) .move
  read (i : Fin l) (u : Axis k) :
    B.pair (.inr (w i,u)) = (path.src i none,path.dst i (some u))

lemma Network.Reach.fixed {B : Network X I} {x y z : X} (h : B.Reach x r y)
    (d : B.link y z .fixed ∨ y=z) : B.Reach x (r+1) z := by
  rcases d with d|rfl
  · exact h.more ⟨_,Or.inl d⟩
  · exact Or.inl h

namespace Walk
variable {B : Network X (Item n N k)} {w : Fin l → Tile n N} (v : Walk B w)

def root := v.path.node 0 none
def last := v.path.node (Fin.last l) none

lemma reaches (u : Layer k) (j : Fin (l+1)) :
    B.Reach v.root (3*j.val+1) (v.path.node j u) := by
  induction j using Fin.induction with
  | zero =>
    cases u with
    | none => exact B.root v.root 1
    | some i => exact (B.root v.root 0).more ⟨_,Or.inl (v.arm 0 i)⟩
  | succ i ih =>
    let a := ih.fixed (v.start i u)
    have b := a.more ⟨_,Or.inl (v.tile i u)⟩
    exact (b.fixed (v.finish i u)).mono (by simp;omega)

def window (height : 3*l+1 ≤ r) : Track (B.Sites v.root r) k l where
  node j u := ⟨_,(v.reaches u j).mono (by omega)⟩
  src i u := ⟨_,((v.reaches u i.castSucc).fixed (v.start i u)).mono (by simp;omega)⟩
  dst i u := ⟨_,(((v.reaches u i.castSucc).fixed (v.start i u)).more
    ⟨_,Or.inl (v.tile i u)⟩).mono (by simp;omega)⟩

variable [Fintype X] (extra : X → X → Prop) (m : 0 ≤ M)

def contains (height : 3*l+1 ≤ r) : Contains (B.scope v.root r extra M m) M w where
  path := v.window height
  arm i u := Network.wire (t:=.radial) (Or.inl (v.arm i u))
  catalyst i j := Network.constant (v.catalyst i j)
  cross i u z e := Network.wire (t:=.diagonal) (Or.inl (v.cross i u z e))
  start i u := (v.start i u).imp
    (fun e => Network.wire (t:=.fixed) (.inl e)) (fun e => Subtype.ext e)
  finish i u := (v.finish i u).imp
    (fun e => Network.wire (t:=.fixed) (.inl e)) (fun e => Subtype.ext e)
  tile i u := Network.wire (t:=.move) (Or.inl (v.tile i u))
  read i u := Network.read (v.read i u)

lemma data (i : Fin n) (t : Walk B (fun j : Fin N => (i,j))) (h : 3*N+1 ≤ r)
    (p : B.pair (.inl i) = (t.root,t.last)) :
    DataTest (B.scope t.root r extra M m) M i :=
  ⟨t.contains extra m h,Network.read p⟩

lemma probe (f : Chain (Tile n N) l) (t : Walk B f) (h : 3*l+1 ≤ r)
    (p : extra t.root t.last) : ProbeTest (B.scope t.root r extra M m) M f :=
  ⟨t.contains extra m h,Network.wire (t:=.move) (Or.inr ⟨rfl,p⟩)⟩

end Walk

end AtgCheck.Probe
