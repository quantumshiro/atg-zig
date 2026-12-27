import AtgCheck.TagRouteReverse

/-! The stable local tag sort followed by gap insertion preserves old order within each digit. Every actual packet is homogeneous. -/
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

namespace Stable
variable {R : Type} [LinearOrder R] (f : Fin q → R)

def perm := Tuple.sort f
def lane := f ∘ perm f

lemma check : Tag.Ordered f (perm f,lane f) := (Tag.ordered_iff ..).mpr rfl

lemma sorted : Monotone (lane f) := (check f).2.1

@[simp] lemma restore (i : Fin q) : lane f ((perm f).symm i) = f i := by simp [lane]

lemma first {i j : Fin q} (h : f i < f j) : (perm f).symm i < (perm f).symm j := by
  by_contra! a
  have e := sorted f a
  simp only [restore] at e
  exact h.not_ge e

lemma tie {i j : Fin q} (e : f i = f j) (lt : i < j) :
    (perm f).symm i < (perm f).symm j := by
  by_contra! a
  rcases a.lt_or_eq with t|t
  · have h : (perm f) ((perm f).symm j) < (perm f) ((perm f).symm i) :=
      (check f).2.2 _ _ t (by simp [e])
    exact lt.asymm (by simpa using h)
  exact lt.ne (((perm f).symm.injective t).symm)

end Stable

namespace Runs
variable (f : Fin q → Fin d) (p : 0 < b)

def move := (Stable.perm f).symm.toEmbedding.trans (place (Stable.lane f) p (Stable.sorted f))

lemma together {i j : Fin q}
    (e : (move f p i).val / b = (move f p j).val / b) : f i = f j := by
  have h := homogeneous (Stable.lane f) p
    (i:=(Stable.perm f).symm i) (j:=(Stable.perm f).symm j) e
  simpa using h

lemma stable {i j : Fin q} (e : f i = f j) (lt : i < j) :
    move f p i < move f p j :=
  monotone (Stable.lane f) p (Stable.sorted f) (Stable.tie f e lt)

end Runs
end Radix

end AtgCheck.TagRoute
