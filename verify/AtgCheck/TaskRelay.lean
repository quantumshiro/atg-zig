import AtgCheck.PaddedWires
import AtgCheck.TaskReplicas

/-! The local equality relays suffice to recover the global shared
assignment. Depth decreases from a copy to its parent. -/
noncomputable section
namespace AtgCheck.Tasks
open Finset AtgCheck.Repack
open scoped Classical
variable {I J C R : Type}

structure Relay (p : Pad I J) where
  parent : J → J
  depth : J → ℕ
  step : ∀ j, match p.origin j with
    | none => parent j = j
    | some i => (j = p.first i ∧ parent j = j) ∨
      (p.origin (parent j) = some i ∧ depth (parent j) < depth j)

namespace Relay
variable {p : Pad I J} (r : Relay p)
variable [Zero C]

def checks (y : J → C) (j : J) : Prop :=
  match p.origin j with
  | none => y j = 0
  | some _ => y j = y (r.parent j)

theorem check_push (x : I → C) (j : J) : r.checks (p.push x) j := by
  have e := r.step j
  cases q : p.origin j with
  | none => simp [checks,Pad.push,q]
  | some i =>
    simp only [q] at e
    rcases e with h|h
    · simp [checks,q,h.2]
    simp [checks,Pad.push,q,h.1]

theorem sound {y : J → C} (ok : ∀ j, r.checks y j) : p.consistent y := by
  suffices e : ∀ n j, r.depth j < n → p.push (p.pull y) j = y j by
    exact fun j => e _ j (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro j hj
    have h := ok j
    have s := r.step j
    cases q : p.origin j with
    | none =>
      simp only [checks,q] at h
      simp [Pad.push,q,h]
    | some i =>
      simp only [checks,q] at h
      simp only [q] at s
      rcases s with ⟨root,_⟩|⟨same,lo⟩
      · simp [Pad.push,Pad.pull,root,p.cover]
      have a := ih (r.parent j) (by omega)
      simpa [Pad.push,same,q,h] using a

theorem iff (y : J → C) : (∀ j, r.checks y j) ↔ p.consistent y := by
  refine ⟨r.sound,fun ok => ?_⟩
  have h : p.push (p.pull y) = y := funext ok
  rw [← h]
  exact r.check_push _

variable [Fintype I] [Fintype J] [Fintype C] [DecidableEq I] [DecidableEq J]
variable [AddCommMonoid R]

def linked (y : J → C) := ∀ j, r.checks y j

theorem contraction (f : (I → C) → R) :
    (∑ y : J → C, if r.linked y then f (p.pull y) else 0) = ∑ x, f x := by
  refine Eq.trans ?_ (p.contraction f)
  exact sum_congr rfl fun y _ => if_congr (r.iff y) rfl rfl


/-- A concrete orientation certificate can be checked without
enumerating any of the exponentially many bit assignments. -/
def edge (p : Pad I J) (parent : J → J) (depth : J → ℕ)
    (j : J) : Bool :=
  match p.origin j with
  | none => decide (parent j = j)
  | some i => decide ((j = p.first i ∧ parent j = j) ∨
      (p.origin (parent j) = some i ∧ depth (parent j) < depth j))

def certify (p : Pad I J) (parent : J → J) (depth : J → ℕ)
    (ok : ∀ j, edge p parent depth j = true) : Relay p where
  parent := parent
  depth := depth
  step j := by
    have h := ok j
    cases e : p.origin j <;> simp [edge,e] at h ⊢ <;> exact h

end Relay
end AtgCheck.Tasks
