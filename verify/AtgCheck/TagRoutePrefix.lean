import AtgCheck.TagRoutePass

/-! One delayed call on an entire list implements a stable sort on a prefix, using zero words for the larger unused suffix. The ordered input positions force all payload movements. -/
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
variable {W : Type} [Zero W] (h : q ≤ m) (p : Equiv.Perm (Fin q))

def source := (p.toEmbedding.trans (Reverse.old h))

lemma filled (x : Fin q → W) :
    Complete.fill (source h p) (x ∘ p) = Complete.fill (Reverse.old h) x := by
  funext i
  by_cases t : i ∈ Complete.used (Reverse.old h)
  · obtain ⟨j,rfl⟩ := t
    have e : source h p (p.symm j) = Reverse.old h j :=
      congrArg (Reverse.old h) (p.apply_symm_apply j)
    rw [← e,Complete.read,Function.comp_apply,p.apply_symm_apply,e,Complete.read]
  have e : i ∈ Complete.idle (source h p) := by
    rintro ⟨j,rfl⟩
    exact t ⟨p j,rfl⟩
  rw [Complete.zero _ _ e,Complete.zero _ _ t]

theorem lift (x : Fin q → W) (v : Fin q → W) (a : Fin m → Fin m) :
    (Complete.Valid (source h p) (Reverse.old h) a ∧ Tag.Valid a
      (Complete.fill (Reverse.old h) x) (Complete.fill (Reverse.old h) v)) ↔
    a = Complete.address (source h p) (Reverse.old h) ∧ v = x ∘ p := by
  have z := Complete.routed (source h p) (Reverse.old h) (x ∘ p) v a
  rwa [filled] at z

variable {R : Type} [LinearOrder R]

structure Proof (m q : ℕ) (R W : Type) where
  order : Tag.Guess R q
  tag : Fin m → Fin m
  words : Fin q → W

def accepts (f : Fin q → R) (x : Fin q → W) (u : Proof m q R W) :=
  Tag.Ordered f u.order ∧ Complete.Valid (source h (perm f)) (Reverse.old h) u.tag ∧
  Tag.Valid u.tag (Complete.fill (Reverse.old h) x) (Complete.fill (Reverse.old h) u.words)

def result (f : Fin q → R) (x : Fin q → W) : Proof m q R W :=
  ⟨Tag.ordered f,Complete.address (source h (perm f)) (Reverse.old h),x ∘ perm f⟩

theorem wired (f : Fin q → R) (x : Fin q → W) (u : Proof m q R W) :
    accepts h f x u ↔ u = result h f x := by
  rcases u with ⟨o,a,w⟩
  simp only [accepts,result,Tag.ordered_iff,lift,Proof.mk.injEq]

end Stable
end Radix

end AtgCheck.TagRoute
