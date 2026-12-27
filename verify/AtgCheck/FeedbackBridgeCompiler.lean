import AtgCheck.FeedbackBridgeGate

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! Compilation to the actual processor, including rejection
and the sign bit. The theorem is simultaneous over every input. -/
open AtgCheck.IslandRam

namespace Board
variable {F : Type} {frame : Bundle F} {z : Size} {d t : ℕ} (u : Board frame z d t)

def beginProgram : List Act := [.lit 1,.store u.words]
def emit (g : Step u.pins) := u.instruction g.2 ++ [.store (u.addr g.1)]
def instructions (gs : List (Step u.pins)) := gs.flatMap u.emit
def finish (i j : ℕ) : List Act := [.load (u.addr i),.guard,.load (u.addr j),.sign]
def compile (c : Circuit u.pins) :=
  u.beginProgram ++ u.instructions c.gates ++ u.finish c.accept c.negative

namespace Has
variable {u} {x : Word u.pins} {r : Bits} {s : State} (h : u.Has x r s)

lemma init {l : List Act} (f : u.Fits l) (x : Word u.pins) :
    u.Has x (fun _ => false) (state u.width ⟨0,u.memory f.flash x⟩ u.beginProgram) := by
  simp only [beginProgram,state,State.update,State.put]
  refine ⟨fun i => ?_,Function.update_self ..,fun i => ?_⟩ <;> dsimp only
  · rw [Function.update_of_ne (ne_of_lt i.isLt),memory,dif_pos i.isLt]
  rw [Function.update_of_ne (show u.addr i ≠ u.words by unfold addr;omega),f.blank _ (by unfold addr;omega)]
  rfl

include h

theorem store (g : Step u.pins) :
    u.Has x (Gate.next x r g) (state u.width s (u.emit g)) ∧
      weight u.width s (u.emit g) = 1 := by
  obtain ⟨a,b⟩ := h.gate g.2
  rw [emit,state_append,weight_append,a,b]
  simp only [state,State.update,State.put,weight,State.weight,mul_one]
  refine ⟨⟨fun i => ?_,?_,fun i => ?_⟩,trivial⟩ <;> dsimp only
  · rw [Function.update_of_ne (show i.val ≠ u.addr g.1 by unfold addr;omega),h.input]
  · rw [Function.update_of_ne (show u.words ≠ u.addr g.1 by unfold addr;omega),h.one]
  by_cases e : i = g.1
  · simp [Gate.next,e]
  rw [Function.update_of_ne (show u.addr i ≠ u.addr g.1 by unfold addr;omega),h.regs,Gate.next,Function.update_of_ne e]

theorem execute (gs : List (Step u.pins)) :
    u.Has x (Gate.after x r gs) (state u.width s (u.instructions gs)) ∧
      weight u.width s (u.instructions gs) = 1 := by
  induction gs generalizing s r with
  | nil => exact ⟨h,rfl⟩
  | cons g gs ih =>
    obtain ⟨a,b⟩ := h.store g
    obtain ⟨c,d⟩ := ih a
    rw [instructions,List.flatMap_cons,state_append,weight_append,b,one_mul]
    exact ⟨c,d⟩

theorem final (i j : ℕ) :
    weight u.width s (u.finish i j) = sign (r i) (r j) := by
  simp only [finish,weight,State.weight,State.update,State.put,h.regs]
  cases r i <;> cases r j <;> decide

end Has

abbrev Capacity (c : Circuit u.pins) := u.Fits (u.compile c)
def make (c : Circuit u.pins) (h : u.Capacity c) := h.flash

theorem works (c : Circuit u.pins) (h : u.Capacity c) (x : Word u.pins) :
    u.amount (u.make c h) x = c.answer x := by
  obtain ⟨a,b⟩ := (Has.init h x).execute c.gates
  rw [make,h.amount]
  change weight _ _ (u.beginProgram ++ u.instructions c.gates ++ u.finish _ _) = _
  rw [weight_append,weight_append,state_append,b,a.final]
  simp [beginProgram,weight,State.weight,Circuit.answer,Circuit.result]

end Board

end Bridge
end AtgCheck.Feedback
