import AtgCheck.TagRoutePrefix

/-! The local scan checks one combined key/payload call, its occupied tag range, sorted keys, stable ties and the canonical dummy suffix. No computation of the expected permutation is part of the check. -/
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
variable {R W : Type} [LinearOrder R] [Zero R] [Zero W] (h : q ≤ m)
  (f : Fin q → R) (x : Fin q → W)

def scan (u : Proof m q R W) :=
  Tag.Valid u.tag
    (Complete.fill (Reverse.old h) (fun i => (f i,x i)))
    (Complete.fill (Reverse.old h) (fun i => (u.order.2 i,u.words i))) ∧
  (∀ i, u.tag (Reverse.old h i) = Reverse.old h (u.order.1 i)) ∧
  StrictMonoOn u.tag {i | q ≤ i.val} ∧ Monotone u.order.2 ∧
    ∀ i j, i < j → u.order.2 i = u.order.2 j → u.order.1 i < u.order.1 j

theorem forced (u : Proof m q R W) : scan h f x u ↔ u = result h f x := by
  constructor
  · rintro ⟨v,acts,suffix,sorted,ties⟩
    have a : Function.Injective u.order.1 := by
      intro i j e
      apply (Reverse.old h).injective
      apply v.1.1
      rw [acts,acts,e]
    have moved (i : Fin q) : (u.order.2 i,u.words i) = (f (u.order.1 i),x (u.order.1 i)) := by
      have t := v.2 (Reverse.old h i)
      rwa [acts,Complete.read,Complete.read] at t
    have o := (Tag.ordered_iff f u.order).mp
      ⟨⟨(Finite.injective_iff_bijective.mp a),fun i => congrArg Prod.fst (moved i)⟩,sorted,ties⟩
    have act (i : Fin q) : u.tag (Reverse.old h i) = source h (perm f) i := by
      rw [acts,o]
      rfl
    have valid : Complete.Valid (source h (perm f)) (Reverse.old h) u.tag :=
      ⟨v.1,act,by rwa [Reverse.suffix]⟩
    have eq := (Complete.canonical_iff _ _ _).mp valid
    have z : u.words = x ∘ perm f := by
      funext i
      exact (congrArg Prod.snd (moved i)).trans (by rw [o]; rfl)
    rcases u with ⟨r,t,w⟩
    rw [result,Proof.mk.injEq]
    exact ⟨o,eq,z⟩
  rintro rfl
  have t := Complete.valid (source h (perm f)) (Reverse.old h)
  have v := (lift h (perm f) (fun i => (f i,x i)) _ _).mpr ⟨rfl,rfl⟩
  exact ⟨v.2,t.2.1,by rw [← Reverse.suffix h]; exact t.2.2,(check f).2⟩

end Stable
end Radix

end AtgCheck.TagRoute
