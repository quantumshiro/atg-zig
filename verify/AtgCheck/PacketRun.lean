import AtgCheck.PacketWindow

/-! A memory access and a read-only answer lookup use different
checks. Only the sorted log connects a guessed read bit to a previous
input or public header, even when a task reuses a port. -/
noncomputable section
namespace AtgCheck.Packets
open Feedback Feedback.Memory Tasks
open scoped Classical

structure Tape where
  top : ℕ
  low : ℕ
  address : Tick (top+low) → ℕ
  init : Tick (top+low) → Option Bool

namespace Tape
variable (r : Tape)

abbrev Time := Tick (r.top+r.low)
abbrev State := RAM.Trace Unit ℕ ℕ (r.top+r.low)
abbrev Exchange := RAM.Traffic ℕ ℕ r.top r.low
abbrev Witness := r.State × r.Exchange

def cpu : RAM Unit ℕ ℕ (r.top+r.low) where
  initial := ()
  address i _ := r.address i
  step i _ x := ((),(r.init i).elim x Bool.toNat)

def Valid (v : r.Witness) := r.cpu.tiled v.1 v.2

theorem unique : ∃! v, r.Valid v := r.cpu.tiled_unique

def reads (v : r.Witness) (n : ℕ) :=
  if h : n < 2^(r.top+r.low) then decide (v.1.2.1 ⟨n,h⟩ = 1) else false

/-- The read and write share an address. There is no intervening
access at the same address. Intervening reads can reuse the previous value. -/
structure Source (atRow : ℕ) (bit : Bool) where
  write : r.Time
  read : r.Time
  time : read.val = atRow
  early : write < read
  data : r.init write = some bit
  fetch : r.init read = none
  same : r.address write = r.address read
  readonly : ∀ i, write < i → i < read → r.address i = r.address read → r.init i = none

theorem fetch {atRow : ℕ} {bit : Bool} (s : r.Source atRow bit) {v : r.Witness}
    (h : r.Valid v) : r.reads v atRow = bit := by
  have trace := ((r.cpu.tiled_iff ..).mp h).1
  obtain ⟨_,read⟩ := (valid_iff ..).mp trace.2.2
  have e := read s.read
  change v.1.2.1 s.read = history r.address (r.cpu.written v.1.1 v.1.2.1) s.read.val (r.address s.read) at e
  let out := r.cpu.written v.1.1 v.1.2.1
  have steady (j : ℕ) (lo : s.write.val+1 ≤ j) (hi : j ≤ s.read.val) :
      history r.address out j (r.address s.read) = out s.write := by
    induction j,lo using Nat.le_induction with
    | base =>
      rw [history]
      simp [s.same]
    | succ j lo ih =>
      have z : j < 2^(r.top+r.low) := (show j < s.read.val from hi).trans s.read.isLt
      let i : r.Time := ⟨j,z⟩
      rw [history]
      simp only [dif_pos z]
      by_cases addr : r.address i = r.address s.read
      · rw [if_pos addr]
        change (r.init i).elim (v.1.2.1 i) Bool.toNat = _
        rw [s.readonly i lo hi addr]
        change v.1.2.1 i = _
        have bit := read i
        change v.1.2.1 i = history r.address out j (r.address i) at bit
        rw [bit,addr]
        exact ih (by omega)
      rw [if_neg addr]
      exact ih (by omega)
  rw [steady _ s.early le_rfl] at e
  change v.1.2.1 s.read = (r.init s.write).elim _ Bool.toNat at e
  rw [s.data] at e
  rw [reads,← s.time,dif_pos s.read.isLt]
  change decide (v.1.2.1 s.read = 1) = _
  rw [e]
  cases bit <;> rfl

structure Connects (start : ℕ) (k : Key) where
  room : Query (2^r.low) k
  source : ∀ i : Fin (key.put k).length, r.Source (start+(i.val+1)) ((key.put k).get i)

theorem key_read {start : ℕ} {k : Key} (p : r.Connects start k)
    {v : r.Witness} (h : r.Valid v) :
    decode (r.reads v) start p.room = key.put k :=
  read_key _ _ fun i => r.fetch (p.source i) h

end Tape
end AtgCheck.Packets
