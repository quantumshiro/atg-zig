import AtgCheck.FeedbackBridgeBoard

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! Each elementary factor is an actual signed accepting count.
The finite tagged verifier is fixed before the program, rail bits,
source or guesses are supplied. -/
open AtgCheck.IslandRam IslandRam.Assembly

lemma update_sign (b : ℕ) (q : Snapshot) (g : ℕ) (i : Op) (h : |q.1.sign| ≤ 1) :
    |(step b q g i).1.sign| ≤ 1 := by
  simp only [step,Registers.tick]
  split
  · rw [Registers.pad];split
    · exact h
    simp [Registers.bad]
  cases i with
  | reject => simp [Registers.dispatch,Registers.bad]
  | guess | accept | branch _ => rw [Registers.dispatch];split <;> simp [Registers.bad,h]
  | act a =>
    rw [Registers.dispatch]
    split
    · rw [Registers.act]
      simp only [abs_mul]
      exact mul_le_one₀ h (abs_nonneg _) (weight_unit _ a)
    simp [Registers.bad]

lemma signed (b : ℕ) (p : ROM) (m : Mem) (w : IslandRam.Tape) :
    |result b p m w| ≤ 1 := by
  have keep (q : Snapshot) (h : |q.1.sign| ≤ 1) :
      |(finish b p q w).1.sign| ≤ 1 := by
    induction w generalizing q with
    | nil => exact h
    | cons g gs ih => exact ih (Assembly.advance b p q g) (update_sign _ _ _ _ h)
  rw [result,Registers.done]
  split
  · exact keep _ (by simp [Registers.initial])
  simp

namespace Board
variable {F : Type} {frame : Bundle F} {s : Size} {d t : ℕ} (u : Board frame s d t)

def clock := Nat.clog 2 (2*u.commands + u.size + 4*u.steps)
abbrev Request := u.Chip × Word u.pins × Slots u.width u.steps
def process (p : u.Request) := (u.machine p.1 p.2.1 p.2.2).device
def alphabet := Catalog.cover u.process u.clock
theorem fits (p : u.Request) : u.alphabet.Fits (u.process p) u.clock :=
  Catalog.covers _ _ p

abbrev Witness := Slots u.width u.steps × u.alphabet.Evidence u.clock

def score (p : u.Chip) (x : Word u.pins) (g : u.Witness) :=
  (u.fits (p,x,g.1)).score Bus.sign g.2

theorem cycles (p : u.Chip) (x : Word u.pins) (r : Slots u.width u.steps) :
    (u.machine p x r).cycles ≤ 2^u.clock := by
  unfold clock
  simp only [Bus.cycles,Bus.image,Bus.beginData,Bus.base,machine,r.size,rom,List.length_ofFn]
  exact Nat.le_pow_clog (by decide) _

theorem machine_step (p : u.Chip) (x : Word u.pins) (r : Slots u.width u.steps) :
    Bus.sign ((u.process (p,x,r)).run (2^u.clock)).1 =
      result u.width (u.rom p) (u.memory p x) r.tape := by
  have q := Bus.value (u.initialized p x r) (u.cycles p x r)
  rw [Device.final] at q
  exact q

theorem verified (p : u.Chip) (x : Word u.pins) :
    ∑ g, u.score p x g = u.amount p x := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun r _ =>
    ((u.fits (p,x,r)).sum Bus.sign).trans (u.machine_step p x r)

theorem trivalent (p : u.Chip) (x : Word u.pins) (g : u.Witness) :
    |u.score p x g| ≤ 1 := by
  let h := u.fits (p,x,g.1)
  change |h.score Bus.sign g.2| ≤ 1
  rw [Catalog.Fits.score]
  split
  · rename_i ok
    rw [(Tag.checked _ _).mp ok]
    change |Bus.sign ((h.machine.run (Fin.last _)).1.val)| ≤ _
    rw [(h.follows _).1,Device.recorded,Fin.val_last,u.machine_step]
    exact signed _ _ _ _
  simp

end Board

end Bridge
end AtgCheck.Feedback
