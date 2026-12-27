import AtgCheck.TagRouteChain
import AtgCheck.Tag

/-! Cell separation. Every local history determines a record. Coupled filters only inspect those records, while the local integral tensor still sums all compatible histories. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

structure Cell where
  Pane : Type
  History : Type
  Record : Type
  [choices : Fintype History]
  [records : Fintype Record]
  record : History → Record
  read : History → Pane → ℤ

attribute [instance] Cell.choices Cell.records

namespace Cell
variable (C : Cell)

def select (s : C.Record) (h : C.History) (x : C.Pane) :=
  if C.record h = s then C.read h x else 0

def total (s : C.Record) (x : C.Pane) := ∑ h, C.select s h x

variable (A : I → Cell) [Fintype I]

abbrev Pins := ∀ i, (A i).Pane
abbrev Plan := ∀ i, (A i).History
abbrev Descriptor := ∀ i, (A i).Record
def code (h : Plan A) : Descriptor A := fun i => (A i).record (h i)
def data (h : Plan A) (x : Pins A) := ∏ i, (A i).read (h i) (x i)
def output (s : Descriptor A) (x : Pins A) := ∏ i, (A i).total (s i) (x i)

def filtered (s : Descriptor A) (h : Plan A) (x : Pins A) :=
  ∏ i, (A i).select (s i) (h i) (x i)

lemma one (h : Plan A) (x : Pins A) :
    filtered A (code A h) h x = data A h x := by simp [filtered,code,data,select]

lemma zero {s : Descriptor A} {h : Plan A} (x : Pins A) (ne : s ≠ code A h) :
    filtered A s h x = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact prod_eq_zero (mem_univ i) (if_neg (Ne.symm hi))

lemma inside (s : Descriptor A) (x : Pins A) :
    output A s x = ∑ h, filtered A s h x := by
  simp only [output,total,Fintype.prod_sum,filtered]

def grouped (f : Descriptor A → ℚ) (x : Pins A) := ∑ s, f s * output A s x
def raw (f : Descriptor A → ℚ) (x : Pins A) := ∑ h, f (code A h) * data A h x

theorem factor (f : Descriptor A → ℚ) (x : Pins A) : raw A f x = grouped A f x := by
  simp only [raw,grouped,inside,Int.cast_sum,mul_sum]
  rw [sum_comm (f:=fun s h => f s * (filtered A s h x:ℚ))]
  refine sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_eq_single (code A h) (fun s hs => ?_),one]
  rw [zero A x hs,Int.cast_zero,mul_zero]

end Cell

end AtgCheck.TagRoute
