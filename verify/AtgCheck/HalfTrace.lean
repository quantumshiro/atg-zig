import AtgCheck.HalfKernel

/-! Recompute the arithmetic of a finite trace from arc lists and
paired charges. The topology of the repacking is a separate obligation. -/
namespace AtgCheck.Halving
open Finset
abbrev Batch := List (ℕ × ℕ)
abbrev Stage := List ℕ × List Batch

structure Trace where
  num : ℕ
  den : ℕ
  m : ℕ
  grouped : ℕ
  remaining : ℕ
  reference : ℕ
  scale : ℕ
  precision : ℕ
  countBits : ℕ
  first : List ℕ
  stages : List Stage

namespace Trace
variable (t : Trace)

def widths (i : ℕ) : List ℕ := (t.first :: t.stages.map Prod.fst).getD i []

def batches : List Batch := t.stages.flatMap Prod.snd
def high (b : Batch) : ℕ := (b.map Prod.fst).sum
def low (b : Batch) : ℕ := (b.map Prod.snd).sum

def cost (b : Batch) := (b.map fun p => (p.1+p.2)^2).sum

def record : Record where
  num := t.num
  den := t.den
  m := t.m
  grouped := t.grouped
  remaining := t.remaining
  reference := t.reference
  scale := t.scale
  blocks := t.stages.length
  energy i := (t.widths i).length * ((t.widths i).map (·^2)).sum
  corrections i := (((t.stages.getD i ([],[])).2).map cost).sum
  width := (t.widths t.stages.length).sum

def limits : Bool := decide (
  Nat.clog 2 t.batches.length ≤ t.countBits ∧
  ∀ b ∈ t.batches, high b*t.scale ≤ t.reference >>> t.precision ∧
    low b*t.scale ≤ t.reference >>> t.precision)

theorem checked (energy : t.record.valid = true) (budgets : t.limits = true) :
    2*t.scale*t.record.total ≤ t.reference ∧
    t.batches.length ≤ 2^t.countBits ∧
    ∀ b ∈ t.batches, high b*t.scale*2^t.precision ≤ t.reference ∧
      low b*t.scale*2^t.precision ≤ t.reference := by
  unfold limits at budgets
  obtain ⟨c,h⟩ := of_decide_eq_true budgets
  refine ⟨t.record.accepted energy,(Nat.clog_le_iff_le_pow (by decide : 1<2)).mp c,?_⟩
  intro b hb
  rw [Nat.shiftRight_eq_div_pow] at h
  exact ⟨(Nat.le_div_iff_mul_le (by positivity)).mp (h b hb).1,
    (Nat.le_div_iff_mul_le (by positivity)).mp (h b hb).2⟩

end Trace
end AtgCheck.Halving
