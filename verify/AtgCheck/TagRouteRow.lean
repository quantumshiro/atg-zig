import AtgCheck.TagRouteFlat

/-! After the block sorts and insertions, each original position has a unique pair consisting of a packet index and an offset. Dummies are included. -/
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

def line (i : Fin (slots L q)) (j : Fin q) :=
  Function.extend (split p L) f (fun _ => dummy) (i,j)

lemma recovers (i : Fin L) : line f dummy p (split p L i).1 (split p L i).2 = f i :=
  (split p L).injective.extend_apply _ _ _

def align (i : Fin (slots L q)) (j : Fin q) :=
  unflat (Runs.move (line f dummy p i) t j)

lemma same (i : Fin (slots L q)) {j w : Fin q}
    (e : (align f dummy p t i j).1 = (align f dummy p t i w).1) :
    line f dummy p i j = line f dummy p i w :=
  Runs.together _ t (congrArg Fin.val e)

lemma order (i : Fin (slots L q)) {j w : Fin q}
    (a : line f dummy p i j = line f dummy p i w) (e : j < w) :
    (align f dummy p t i j).1 < (align f dummy p t i w).1 ∨
    (align f dummy p t i j).1 = (align f dummy p t i w).1 ∧
    (align f dummy p t i j).2 < (align f dummy p t i w).2 :=
  lex_unflat (Runs.stable _ t a e)

def trip (x : Fin (slots L q) × Fin q) :=
  let a := align f dummy p t x.1 x.2
  (flat x.1 a.1, a.2)

lemma unique : Function.Injective (trip f dummy p t) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ e
  obtain ⟨a,c⟩ := Prod.mk.inj e
  obtain ⟨rfl,w⟩ := coordinates a
  have h := Prod.ext w c
  exact Prod.ext rfl ((Runs.move (line f dummy p i) t).injective
    (finProdFinEquiv.symm.injective h))

end Block
end Radix

end AtgCheck.TagRoute
