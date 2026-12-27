import AtgCheck.TagRouteMemory

/-! Exact RAM verification by the lifted radix scan. Any accepted execution, including initialization and canonical padding transitions, has the unique chronological trace and signed output. -/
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

namespace Memory
open AtgCheck.Feedback AtgCheck.Feedback.Memory
variable {A D S : Type} [LinearOrder A] [Fintype A] [Zero D] [LinearOrder D]
  (p : 0 < q) (t : 0 < b) (s : 0 < r) (j : ℕ)
  (space : Fintype.card A * 2^g ≤ r^j) (machine : RAM S A D g)

abbrev Trace (S D : Type) (g : ℕ) := (RAM.Clock g → S) × (Tick g → D)

def verify (u : Trace S D g) :=
  u.1 0 = machine.initial ∧
  (∀ i : Tick g, u.1 i.succ = (machine.step i (u.1 i.castSucc) (u.2 i)).1) ∧
  (order p t s (machine.addr u.1) j space).Local u.2 (machine.written u.1 u.2)

theorem checked (u : Trace S D g) :
    verify p t s j space machine u ↔ u = (machine.states,machine.reads) := by
  let evidence (v : Trace S D g) : Tag.Evidence S A D g :=
    (v.1,v.2,Tag.ordered (rows (machine.addr v.1) v.2 (machine.written v.1 v.2)))
  have eq : verify p t s j space machine u ↔ Tag.localCheck machine (evidence u) := by
    simp only [verify,Tag.localCheck,evidence,Tag.ordered_iff,Tag.memory,scan,true_and]
  rw [eq,Tag.checked]
  exact ⟨fun e => congrArg (fun y : Tag.Evidence S A D g => (y.1,y.2.1)) e,
    fun t => by rw [t];rfl⟩

theorem signed [Fintype S] [Fintype D] (sign : S → ℤ) :
    ∑ u, (if verify p t s j space machine u then sign (u.1 (Fin.last _)) else 0) =
      sign (machine.states (Fin.last _)) := by
  rw [Fintype.sum_eq_single (machine.states,machine.reads)]
  · rw [if_pos ((checked ..).mpr rfl)]
  exact fun u e => if_neg (fun h => e ((checked ..).mp h))

end Memory
end Radix

end AtgCheck.TagRoute
