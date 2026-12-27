import AtgCheck.FeedbackBridgeScript

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! Distribute whole tasks, preserving the two consumers of
every free message bit. One extra job accounts for the sign. -/
namespace Task
variable {B X M : Type} [Fintype M] {n : ℕ} (t : Task B X)

abbrev Job := Option t.graph.T

def eval (i : t.Job) (b : B) (x : X) (r : t.graph.Wire) : ℤ :=
  i.elim t.sign (t.graph.ports.perTask t.graph.keys (t.external b x) r)

theorem trivalent (i : t.Job) (b : B) (x : X) (r : t.graph.Wire) :
    |t.eval i b x r| ≤ 1 := by
  cases i with
  | none => simp [eval,sign,apply_ite abs]
  | some i =>
    simp only [eval,Option.elim_some,Tasks.Ports.perTask,abs_prod]
    refine prod_le_one (fun _ _ => abs_nonneg _) (fun p _ => ?_)
    rw [t.graph.ports.agrees t.graph.covers]
    exact abs_le.mpr (Tasks.answer_unit _)

def layout (h : M ≃ Fin t.graph.bits) : (M → Bool) ≃ t.graph.Wire :=
  h.arrowCongr (Equiv.refl _)

theorem contraction (h : M ≃ Fin t.graph.bits) (b : B) (x : X) :
    (t.integer b x:ℝ) = ∑ r, ∏ i, (t.eval i b x (t.layout h r):ℝ) := by
  rw [integer,Tasks.Panel.Block.signed,mul_sum,Int.cast_sum]
  symm
  refine Fintype.sum_equiv (t.layout h) _ _ (fun r => ?_)
  rw [Fintype.prod_option,Int.cast_mul]
  simp only [eval,atPins,IslandRam.inputOf,Tasks.Panel.Block.run,Int.cast_prod,
    Option.elim_some,Option.elim_none]
  rfl

def packet (own : t.Job → Fin n) (u : Fin n) (b : B) (x : X) (r : t.graph.Wire) :=
  ∏ i ∈ univ.filter (own · = u), t.eval i b x r

theorem unit (own : t.Job → Fin n) (u : Fin n) (b : B) (x : X) (r : t.graph.Wire) :
    |t.packet own u b x r| ≤ 1 := by
  rw [packet,abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => t.trivalent ..)

end Task

end Bridge
end AtgCheck.Feedback
