import AtgCheck.FeedbackBridgeScale
import AtgCheck.IslandRam

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! The elementary network consists of identical raw RAM
interpreters. Only their literal instructions, input words and
local pin values can vary. The source and duplicated traffic
are supplied as data, separately from the program words. -/
open AtgCheck.IslandRam
variable {F : Type} {frame : Bundle F} {s : Size} {d t : ℕ}

structure Board (frame : Bundle F) (s : Size) (d t : ℕ) where
  width : ℕ
  steps : ℕ
  commands : ℕ
  constants : ℕ
  rails : ℕ
  bucket : ℕ
  large : 5 ≤ width
  step : 0 < steps
  nonempty : 0 < commands
  read : Fin t → frame.Index → Word rails
  divide : Fin t × Fin bucket ≃ Fin (16*s.limit)

namespace Board
variable (u : Board frame s d t)

theorem pos : 0 < u.width := (by decide : 0 < 5).trans_le u.large

abbrev Field := Fin (2^u.width)
abbrev Command := Fin 32 × u.Field
abbrev Chip := (Fin u.commands → u.Command) × (Fin u.constants → u.Field)
abbrev Firmware := Fin t → u.Chip
abbrev Input := u.Firmware × Word d × Word (16*s.limit)

def pins := u.rails+(d+u.bucket)
def words := Contiguous.count u.width u.pins
def size := u.words + u.constants

def opcode (c : u.Command) : Raw := (c.1.val,c.2.val)
def rom (p : u.Chip) : ROM := List.ofFn (u.opcode ∘ p.1)
def localPins (i : Fin t) (x : frame.Index) (src : Word d) (wire : Word (16*s.limit)) :
    Word u.pins :=
  Fin.append (u.read i x) (Fin.append src (fun j => wire (u.divide (i,j))))

def packed (x : Word u.pins) (i : Fin u.words) :=
  (IslandRam.Word.code ((Contiguous.plan u.pos u.pins).fill x i)).val

def memory (p : u.Chip) (x : Word u.pins) : Mem := fun i =>
  if h : i < u.words then u.packed x ⟨i,h⟩
  else if w : i-u.words < u.constants then (p.2 ⟨i-u.words,w⟩).val else 0

def machine (p : u.Chip) (x : Word u.pins) (r : Slots u.width u.steps) : Bus :=
  ⟨u.width,u.rom p,u.size,u.memory p x,r.tape⟩

theorem initialized (p : u.Chip) (x : Word u.pins) (r : Slots u.width u.steps) :
    (u.machine p x r).Initialized := by
  intro i h
  change u.words + u.constants ≤ i at h
  change u.memory _ _ _ = _
  rw [memory,dif_neg (by omega),dif_neg (by omega)]

def amount (p : u.Chip) (x : Word u.pins) :=
  ∑ r : Slots u.width u.steps, Assembly.result u.width (u.rom p) (u.memory p x) r.tape

def devices : Devices u.Input frame t := fun i a x =>
  u.amount (a.1 i) (u.localPins i x a.2.1 a.2.2)

def integer (a : u.Input) (x : frame.Index) :=
  ∏ i, u.amount (a.1 i) (u.localPins i x a.2.1 a.2.2)

theorem value (a : u.Input) (x : frame.Index) :
    network u.devices a x = (u.integer a x:ℝ) := by
  simp [network,integer,devices]

end Board

end Bridge
end AtgCheck.Feedback
