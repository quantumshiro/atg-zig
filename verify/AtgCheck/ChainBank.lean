import AtgCheck.TerminalFusion
import AtgCheck.LiftContraction

/-! Separate processor banks for surviving terms and the first terms
cut on each branch. The row index retains multiplicity even when two
codes and powers coincide. -/
noncomputable section
namespace AtgCheck.Chain
open Finset Tasks.Panel Terminal
open scoped Classical

structure Bank where
  Index : Type
  [finite : Fintype Index]
  exponent : Index → ℤ
  program : Index → Block

attribute [instance] Bank.finite

namespace Bank
def empty : Bank := ⟨Empty,Empty.elim,Empty.elim⟩
def single (e : ℤ) (b : Block) : Bank := ⟨Unit,fun _ => e,fun _ => b⟩
def value (b : Bank) :=
  ∑ i, (2:ℚ)^(b.exponent i) * ((b.program i).signed:ℚ)
def cpu (b : Bank) := IslandRam.Cells.direct (desc b.exponent b.program)

theorem realize (b : Bank) :
    b.cpu.signed = b.value ∧ (b.cpu.support.card:ℤ) = ∑ i, (b.program i).paths :=
  Terminal.realize b.exponent b.program

variable {I : Type} [Fintype I]

def merge (b : I → Bank) : Bank where
  Index := Σ i, (b i).Index
  exponent x := (b x.1).exponent x.2
  program x := (b x.1).program x.2

theorem collect (b : I → Bank) :
    (merge b).value = ∑ i, (b i).value := by
  exact Fintype.sum_sigma (fun z : Σ i, (b i).Index =>
    (2:ℚ)^((b z.1).exponent z.2) * (((b z.1).program z.2).signed:ℚ))

theorem permute {b c : Bank} (f : b.Index ≃ c.Index)
    (exp : ∀ i, b.exponent i = c.exponent (f i))
    (body : ∀ i, b.program i = c.program (f i)) :
    b.cpu.signed = c.cpu.signed ∧ b.cpu.support.card = c.cpu.support.card := by
  constructor
  · rw [b.realize.1,c.realize.1,value,value,← f.sum_comp]
    exact sum_congr rfl fun i _ => by rw [exp,body]
  apply Int.ofNat_inj.mp
  rw [b.realize.2,c.realize.2,← f.sum_comp]
  exact sum_congr rfl fun i _ => by rw [body]

@[simp] theorem zero : empty.value = 0 := by
  change (∑ i : Empty, (2:ℚ)^(empty.exponent i) * ((empty.program i).signed:ℚ)) = 0
  rw [show (univ : Finset Empty) = ∅ from by ext i; exact i.elim, sum_empty]

@[simp] theorem one (e : ℤ) (b : Block) : (single e b).value = (2:ℚ)^e * (b.signed:ℚ) := by
  change (∑ _ : Unit, (2:ℚ)^e * (b.signed:ℚ)) = _
  simp

end Bank

structure Output where
  kept : Bank
  discarded : Bank

namespace Output
variable {I : Type} [Fintype I]

def terminal (keep : Bool) (e : ℤ) (b : Block) : Output :=
  if keep then ⟨Bank.single e b,Bank.empty⟩ else ⟨Bank.empty,Bank.single e b⟩

def value (x : Output) := x.kept.value + x.discarded.value

def merge (x : I → Output) : Output :=
  ⟨Bank.merge fun i => (x i).kept,Bank.merge fun i => (x i).discarded⟩

theorem stop (keep : Bool) (e : ℤ) (b : Block) :
    (terminal keep e b).value = (2:ℚ)^e * (b.signed:ℚ) := by
  cases keep <;> simp [value,terminal]

theorem total (x : I → Output) : (merge x).value = ∑ i, (x i).value := by
  simp only [value,merge,Bank.collect,sum_add_distrib]

theorem execute (x : Output) :
    x.kept.cpu.signed + x.discarded.cpu.signed = x.value := by
  rw [x.kept.realize.1,x.discarded.realize.1,value]

end Output
end AtgCheck.Chain
