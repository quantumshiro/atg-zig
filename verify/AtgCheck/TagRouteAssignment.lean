import AtgCheck.TagRouteRow

/-! Global order before the stable packet sort. Equal digits preserve the old order across and within blocks. Every nonempty packet has one common digit. -/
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

def packets (L q d b : ℕ) := slots L q * (slots q b + d)

def assignment : Fin L ↪ Fin (packets L q d b) × Fin b :=
  (split p L).trans ⟨trip f dummy p t,unique f dummy p t⟩

def box (i : Fin L) := (assignment f dummy p t i).1
def within (i : Fin L) := (assignment f dummy p t i).2

lemma one {i j : Fin L} (e : box f dummy p t i = box f dummy p t j) : f i = f j := by
  have eq (x y : Fin (slots L q) × Fin q)
      (z : (trip f dummy p t x).1 = (trip f dummy p t y).1) :
      line f dummy p x.1 x.2 = line f dummy p y.1 y.2 := by
    rcases x with ⟨a,b'⟩
    rcases y with ⟨c,d'⟩
    obtain ⟨g,h⟩ := coordinates z
    change a = c at g
    subst c
    exact same f dummy p t a h
  simpa [recovers] using eq (split p L i) (split p L j) e

lemma lane {i j : Fin L} (a : f i = f j) (e : i < j) :
    box f dummy p t i < box f dummy p t j ∨
      box f dummy p t i = box f dummy p t j ∧ within f dummy p t i < within f dummy p t j := by
  have h : line f dummy p (split p L i).1 (split p L i).2 =
    line f dummy p (split p L j).1 (split p L j).2 := by rw [recovers,recovers,a]
  have z := lex_split p e
  unfold box within assignment
  simp only [Function.Embedding.trans_apply]
  generalize split p L i = x at h z ⊢
  generalize split p L j = y at h z ⊢
  rcases x with ⟨u,v⟩
  rcases y with ⟨r,w⟩
  dsimp only at h z ⊢
  rcases z with z|⟨rfl,z⟩
  · exact Or.inl (early z ..)
  rcases order f dummy p t u h z with g|⟨g,l⟩
  · exact Or.inl (tied _ g)
  exact Or.inr ⟨congrArg (flat u) g,l⟩

end Block
end Radix

end AtgCheck.TagRoute
