import AtgCheck.TagRouteGap

/-! Connect the physical block sort and reverse call to the lifted stable permutation of full records. Every old word is delivered exactly at its computed slot. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Radix
open Packing
variable {L q d b m g a r : ℕ}

namespace Block
variable (f : Fin L → Fin d) (dummy : Fin d) (p : 0 < q) (t : 0 < b)

variable {W : Type} [Zero W] (h : q ≤ m) (fit : (slots q b+d)*b ≤ m)
  (x : Fin L → W)

def data (i : Fin (slots L q)) (j : Fin q) :=
  Function.extend (split p L) x (fun _ => 0) (i,j)

def wire (i : Fin (slots L q)) :=
  (Device.result t h fit (line f dummy p i) (data p x i)).2.2

def read (j : Fin (packets L q d b)) (u : Fin b) :=
  let a := unflat (m:=slots L q) (q:=slots q b+d) j
  wire f dummy p t h fit x a.1 (Reverse.old fit (flat a.2 u))

lemma amount (i : Fin (slots L q)) (j : Fin q) :
    read f dummy p t h fit x (trip f dummy p t (i,j)).1 (trip f dummy p t (i,j)).2 =
      data p x i j := by
  let a := align f dummy p t i j
  have e : unflat (flat i a.1) = (i,a.1) := finProdFinEquiv.symm_apply_apply _
  change read f dummy p t h fit x (flat i a.1) a.2 = _
  unfold read
  dsimp only
  rw [e]
  exact (congrArg (fun z => wire f dummy p t h fit x i (Reverse.old fit z))
    (linear (Runs.move (line f dummy p i) t j))).trans
      (Device.sends _ _ _ _ _ _)

lemma contents (i : Fin L) :
    read f dummy p t h fit x (box f dummy p t i) (within f dummy p t i) = x i :=
  (amount f dummy p t h fit x (split p L i).1 (split p L i).2).trans
    ((split p L).injective.extend_apply x (fun _ => 0) i)

def output (j : Fin (packets L q d b*b)) :=
  let a := unflat j
  read f dummy p t h fit x (Stable.perm (key f dummy p t) a.1) a.2

theorem forward (i : Fin L) :
    output f dummy p t h fit x (place f dummy p t i) = x i := by
  have e : unflat (place f dummy p t i) =
      ((Stable.perm (key f dummy p t)).symm (box f dummy p t i),within f dummy p t i) :=
    finProdFinEquiv.symm_apply_apply _
  simp only [output,e,Equiv.apply_symm_apply,contents]

end Block
end Radix

end AtgCheck.TagRoute
