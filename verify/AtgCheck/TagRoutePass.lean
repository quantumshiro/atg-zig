import AtgCheck.TagRouteAssignment

/-! Global stable sorting by packet digit preserves exactly the desired order of the real records, even with internal alignment gaps. -/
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

def key (j : Fin (packets L q d b)) :=
  if e : ∃ i, box f dummy p t i = j then f e.choose else dummy

lemma present (i : Fin L) : key f dummy p t (box f dummy p t i) = f i := by
  let e : ∃ j, box f dummy p t j = box f dummy p t i := ⟨i,rfl⟩
  rw [key,dif_pos e]
  exact one f dummy p t e.choose_spec

def next (i : Fin L) :=
  flat ((Stable.perm (key f dummy p t)).symm (box f dummy p t i)) (within f dummy p t i)

def place : Fin L ↪ Fin (packets L q d b*b) where
  toFun := next f dummy p t
  inj' _ _ e := by
    obtain ⟨a,b⟩ := coordinates e
    exact (assignment f dummy p t).injective
      (Prod.ext ((Stable.perm (key f dummy p t)).symm.injective a) b)

theorem orderBy {i j : Fin L} (a : f i < f j) :
    place f dummy p t i < place f dummy p t j := by
  apply early
  exact Stable.first _ (by rwa [present,present])

theorem ties {i j : Fin L} (a : f i = f j) (e : i < j) :
    place f dummy p t i < place f dummy p t j := by
  rcases lane f dummy p t a e with g|⟨g,h⟩
  · exact early (Stable.tie (key f dummy p t) (by rwa [present,present]) g) _ _
  change next f dummy p t i < next f dummy p t j
  rw [next,next,g]
  exact tied _ h

end Block
end Radix

end AtgCheck.TagRoute
