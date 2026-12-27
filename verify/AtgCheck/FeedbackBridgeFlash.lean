import AtgCheck.FeedbackBridgeBoard

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! Deterministic linear programs for the very same boards.
Unused ROM addresses reject. Registers above the packed input
start at zero. This compilation is independent of the pin values. -/
open AtgCheck.IslandRam
namespace Board
variable {F : Type} {frame : Bundle F} {s : Size} {d t : ℕ} (u : Board frame s d t)

def program (l : List Act) := Exact.halt (linear l)

theorem size_program (l : List Act) : (program l).length = l.length+2 := by
  simp [program,Exact.halt,linear]

lemma small_op (p n : ℕ) (i : Op) : (Assembly.encode p n i).1 < 32 := by
  cases i with
  | act a => cases a <;> simp [Assembly.encode]
  | _ => simp [Assembly.encode]

structure Fits (l : List Act) : Prop where
  code : (program l).length ≤ u.commands
  time : l.length < u.steps
  arg : ∀ i, (Assembly.entry (program l) i).2 < 2^u.width

namespace Fits
variable {u} {l : List Act} (h : u.Fits l)

def flash : u.Chip :=
  (fun i => (⟨(Assembly.entry (program l) i.val).1,small_op ..⟩,
    ⟨(Assembly.entry (program l) i.val).2,h.arg _⟩), fun _ => ⟨0,Nat.two_pow_pos _⟩)

theorem read (pc : ℕ) :
    Assembly.read (u.rom h.flash) pc = Assembly.read (Assembly.compile (program l)) pc := by
  rw [Assembly.loaded]
  by_cases hp : pc < u.commands
  · rw [Assembly.read,rom,List.getD,List.getElem?_eq_getElem (by simpa),Option.getD_some,
      List.getElem_ofFn]
    rfl
  have stop := h.code.trans (not_lt.mp hp)
  simp [Assembly.read,List.getD,rom,hp,Assembly.entry,List.drop_eq_nil_of_le stop,
    Assembly.encode]

theorem execute (x : Word u.pins) (w : Slots u.width u.steps) :
    Assembly.result u.width (u.rom h.flash) (u.memory h.flash x) w.tape =
      IslandRam.run u.width ⟨0,u.memory h.flash x⟩ (program l) w.tape := by
  rw [← Assembly.correct]
  have eq : Assembly.advance u.width (u.rom h.flash) =
      Assembly.advance u.width (Assembly.compile (program l)) := by
    funext q g
    rw [Assembly.advance,Assembly.advance,Assembly.instr,h.read]
    rfl
  simp only [Assembly.result,Assembly.finish,eq]

theorem amount (x : Word u.pins) :
    u.amount h.flash x = weight u.width ⟨0,u.memory h.flash x⟩ l := by
  let v : State := ⟨0,u.memory h.flash x⟩
  have e := Exact.det (b:=u.width) l (fun r => r=v) (fun _ => True)
    (weight u.width v l) (fun _ h => ⟨trivial,by rw [h]⟩)
  have tm : ∀ _ : Unit, (zeros l.length).length < u.steps := by simp [h.time]
  rw [Board.amount]
  simp only [h.execute]
  simpa only [id_eq,Fintype.sum_unique,v,program] using e.total tm (s:=v) rfl id rfl

theorem blank (x : Word u.pins) {i : ℕ} (hi : u.words ≤ i) :
    u.memory h.flash x i = 0 := by
  rw [memory,dif_neg (not_lt.mpr hi)]
  split <;> rfl

end Fits
end Board

end Bridge
end AtgCheck.Feedback
