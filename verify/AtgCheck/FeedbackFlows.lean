import AtgCheck.FeedbackGroups

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Balance

/-! Move messages to the owners of their tasks. Both endpoints of a
self-pair are charged, even though they lie on the same factor. -/

open Relay
variable {T : ℕ} {I : Type} [Fintype I]

namespace Messages

def group (m : I → I → ℕ) (a : I → Fin T) : Matrix T :=
  fun u v => ∑ i ∈ set a u, ∑ j ∈ set a v, m i j

def loadAt (m : I → I → ℕ) (i : I) := ∑ j, (m i j+m j i)

lemma balance (m : I → I → ℕ) : ∑ i, loadAt m i = 2*∑ i, ∑ j, m i j := by
  simp only [loadAt,sum_add_distrib,two_mul]
  exact congrArg (_ + ·) (sum_comm)

theorem coalesce (m : I → I → ℕ) (a : I → Fin T) (u : Fin T) :
    incident (group m a) u = ∑ i ∈ set a u, loadAt m i := by
  rw [incident,sum_add_distrib]
  unfold group
  simp only [loadAt,sum_add_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_fiberwise _ a _
  rw [sum_comm (s:=set a u)]
  exact sum_fiberwise _ a _

theorem conserve (m : I → I → ℕ) (a : I → Fin T) :
    total (group m a) = ∑ i, ∑ j, m i j := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [←double,←balance]
  simp only [coalesce]
  exact sum_fiberwise _ _ _

end Messages

namespace Relay
variable {p : ℕ}

def send (q : ℕ) (x y : I → Fin T) : Messages.Matrix T := fun i j =>
  2*q*(((set y i \ set x i).filter fun k => x k = j).card)

theorem outgoing (q : ℕ) (x y : I → Fin T) (i : Fin T) :
    ∑ j, send q x y i j = 2*q*(set y i \ set x i).card := by
  unfold send
  rw [←mul_sum]
  exact congrArg (2*q*·) (card_eq_sum_card_fiberwise (f:=x) (t:=univ)
    (fun _ _ => mem_univ _)).symm

lemma reverse (x y : I → Fin T) (i j : Fin T) :
    ((set y i \ set x i).filter fun k => x k = j) =
      ((set x j \ set y j).filter fun k => y k = i) := by
  ext k
  simp [set]
  grind

theorem incoming (q : ℕ) (x y : I → Fin T) (i : Fin T) :
    ∑ j, send q x y j i = 2*q*(set x i \ set y i).card := by
  rw [←outgoing]
  exact sum_congr rfl fun j _ => by rw [send,send,reverse]

theorem count (q : ℕ) (x : I → Fin T) (e : Assignment I T p) (i : Fin T) :
    Messages.incident (send q x (after e)) i = 2*q*moved x e i := by
  rw [Messages.incident,sum_add_distrib,incoming,outgoing,add_comm,moved,mul_add]

end Relay
end Balance
end AtgCheck.Feedback
