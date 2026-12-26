import AtgCheck.FeedbackChannel

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Balance.Messages
open Equiv

variable {T : ℕ}

def wires (m u : Matrix T) : Raw m ⊕ Raw u ≃ Raw (fun a b => m a b + u a b) :=
  (sigmaSumDistrib (fun i => Σ j, Fin (m i j)) (fun i => Σ j, Fin (u i j))).symm.trans
    (sigmaCongrRight fun i =>
      (sigmaSumDistrib (fun j => Fin (m i j)) (fun j => Fin (u i j))).symm.trans
        (sigmaCongrRight fun _ => finSumFinEquiv))

lemma before (m u : Matrix T) (x : Raw m) :
    (wires m u (.inl x)).1 = x.1 ∧
    (wires m u (.inl x)).2.1 = x.2.1 ∧
    (wires m u (.inl x)).2.2.val = x.2.2.val := ⟨rfl,rfl,rfl⟩

lemma after (m u : Matrix T) (x : Raw u) :
    (wires m u (.inr x)).1 = x.1 ∧
    (wires m u (.inr x)).2.1 = x.2.1 ∧
    (wires m u (.inr x)).2.2.val = m x.1 x.2.1 + x.2.2.val := ⟨rfl,rfl,rfl⟩

end Balance.Messages

namespace Budget.Assignment
open Balance Balance.Messages
open StageDescent.Series
variable {b : Budget} {I : Type} [Fintype I] {n : ℕ}
  {j : b.Table I n} (x : b.Assignment j)

def tasks := group j.links x.owner
def relays : Matrix (T n) := fun u v =>
  ∑ d, Relay.send (b.Q n) (j.old x.owner d) (Relay.after (x.rails d)) u v

abbrev length := total (packed (b.Q n) (j.full x.owner x.rails (b.Q n)))

def channel {F C X : Type} [Fintype F] [Fintype C] (r : Raw x.tasks ≃ F ⊕ C)
    (copy : X → Raw x.relays → Bool) : Channel X x.length where
  pack := pack _ (b.qpos n) (wires x.tasks x.relays) copy
  Free := F
  Checked := C
  fields := r

lemma fits : x.length ≤ b.limit n ∧ b.Q n ∣ x.length := ⟨x.size,x.whole⟩

end Budget.Assignment
end AtgCheck.Feedback
