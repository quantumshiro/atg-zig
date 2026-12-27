import AtgCheck.PlatformReports

/-! A report channel for an arbitrary retained setting. The old exponent
fixes the encoding before the exterior argument or tape is read. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Link
open OAI.NumberTheory.Transcendence Tensor
open Finset
open scoped Classical

variable {A B X F : Type} {L : Layout F X} {s : Size} {v l n k : ℕ}
  (c : Controller L A s) (a : Accelerator A X v) (j : ℤ)

def depth (s : Size) (bits : ℕ) := s.m+1+bits+1

def scanner : Report (fun p => Main.exponent c a p = j) (depth s a.bits) :=
  (Report.compile _ (by
    have cap := Fintype.card_le_of_injective _ (encode c a).injective
    rw [words] at cap
    unfold depth
    rw [pow_succ]
    have : 0 < 2^(s.m+1+a.bits) := by positivity
    omega)).some

namespace Report
variable {c a j} {m : ℕ} (d : Report (fun p => Main.exponent c a p = j) m)
  (t : Task B X) (room : t.graph.bits + (2*m+1) ≤ l)
  (o : t.Job → Fin n)

def channel : Link c a t l n where
  wire := {
    pack := {
      Bit := Fin t.graph.bits ⊕ d.scan.Bit
      Moved := Empty
      atBit := (Function.Embedding.nonempty_of_card_le (by
        simp only [Fintype.card_sum,Fintype.card_fin,d.width,Fintype.card_empty,Nat.add_zero]; exact room)).some
      read _ e := e.elim }
    Free := Fin t.graph.bits
    Checked := d.scan.Bit
    fields := Equiv.refl _ }
  layout := Equiv.refl _
  send := d.send
  owner := o

variable (pins : View X (Word k) n l)

structure Access where
  owner : Option d.scan.Row → Fin n
  pin : Option d.scan.Row → Fin 3 → Fin k
  seen : ∀ r x z, pins (owner r) x z ∘ pin r =
    (d.channel t room o).wire.reports z ∘ d.scan.terminal r
  padder : Padding (d.channel t room o) → Fin n
  zero : Padding (d.channel t room o) → Fin k
  pad : ∀ i x z, pins (padder i) x z (zero i) = z i.val

variable {d t room o pins} (u : Access d t room o pins)
include u

def addresses : Addresses (d.channel t room o) j pins (Option d.scan.Row) where
  worker := u.owner
  probe := u.pin
  source := d.scan.terminal
  mapped := u.seen
  distinguish := d.separates
  mover := Empty.elim
  left := Empty.elim
  right := Empty.elim
  sent i := Empty.elim i
  received i := Empty.elim i
  padder := u.padder
  address := u.zero
  padding := u.pad

theorem length (jobs : Fin n → List (Op k)) :
    ∑ i, ((addresses u).fields.schedule jobs i).length =
      Fintype.card (Padding (d.channel t room o)) + (m+2) +
        ∑ i, (jobs i).length := by
  rw [Fields.count,Fintype.card_option,d.count]
  have zero : Fintype.card (d.channel t room o).wire.pack.Moved = 0 := by
    exact Fintype.card_eq_zero (α:=Empty)
  rw [zero,Nat.zero_add]

theorem fits {i : Fin n} (jobs : Fin n → List (Op k)) (rom time : ℕ)
    (code : 412*(Fintype.card (Padding (d.channel t room o)) + (m+2) +
      ∑ r, (jobs r).length) + 12 ≤ rom)
    (clock : 412*(Fintype.card (Padding (d.channel t room o)) + (m+2) +
      ∑ r, (jobs r).length) + 11 ≤ time) :
    412*((addresses u).fields.schedule jobs i).length+12 ≤ rom ∧
    412*((addresses u).fields.schedule jobs i).length+11 ≤ time := by
  rw [←length u jobs] at code clock
  have le := single_le_sum (f:=fun r => ((addresses u).fields.schedule jobs r).length)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

end Report
end AtgCheck.Feedback.Bridge.Link
