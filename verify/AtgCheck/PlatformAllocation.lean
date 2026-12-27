import AtgCheck.PlatformTape
import AtgCheck.PlatformBatch

/-! The choice of processor owners precedes the source and the path
assignment. Use the same per-worker bounds for every public setting. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

variable {F : Type} {frame : Bundle F} {b : Budget} {n : ℕ} {D : ℕ → ℕ}
  {u : Board frame (b.controller n) ((h n)^2) (T n)}
  {y : Display u.Input frame.Index (V n) (D n)}
  {p : Catalog y.Port frame.Index}

namespace Dispatch
open Balance Budget

structure Window (b : Budget) (n : ℕ) : Prop where
  alignment : b.Aligned n
  image : Dictionary.size ≤ (h n)^2
  branch : b.D n+1 ≤ b.m n
  allocation : ∀ (I : Type) [Fintype I] [LinearOrder I] (j : b.Table I n),
    b.Caps j → ∃ x : b.Assignment j, x.Fits 12

theorem eventual (b : Budget) : ∀ᶠ n in atTop, Window b n := by
  filter_upwards [b.eventual,Dictionary.eventual,b.branch,b.fits (Slow.const J 12)]
    with n a i d f
  exact ⟨a,i,d,f⟩

structure Chip (u : Board frame (b.controller n) ((h n)^2) (T n)) : Prop where
  commands : ⌊(b.B n:ℝ)/T n⌋₊ ≤ u.commands
  clock : b.L n ≤ u.steps
  rom : u.commands < 2^u.width
  regs : u.addr 7 < 2^u.width

structure Load (u : Board frame (b.controller n) ((h n)^2) (T n)) where
  Id : Type
  [finite : Fintype Id]
  [order : LinearOrder Id]
  jobs : b.Table Id n
  caps : b.Caps jobs
  perm : ∀ _ : b.Assignment jobs, Equiv.Perm frame.Index
  stays : ∀ x, frame.layout.Local frame.layout (perm x)
  ops : b.Assignment jobs → Fin (T n) → List (Link.Op u.pins)
  header : ∀ x i, 412*((ops x i).length:ℝ) ≤
    (↑(∑ z ∈ Relay.set x.owner i, jobs.auxiliary z):ℝ) + (Series.P b.A n:ℝ)/b.Q n * hp b.c n
  work : ∀ x i, 412*((ops x i).length:ℝ) ≤
    (↑(∑ z ∈ Relay.set x.owner i, jobs.work z):ℝ) + (Series.P b.A n:ℝ)*hp b.c n

attribute [instance] Load.finite Load.order

namespace Load
variable (l : Load u)

abbrev Choice := {x : b.Assignment l.jobs // x.Fits 12}

def choose (h : Window b n) : l.Choice :=
  let pick := h.allocation _ l.jobs l.caps
  ⟨pick.choose,pick.choose_spec⟩

def output (h : Window b n) (x : l.Choice) : Output u :=
  Dispatch.output u x.val h.alignment (l.perm x.val) (l.stays x.val)

theorem fits (board : Chip u) (x : l.Choice) (i : Fin (T n)) :
    412*(l.ops x.val i).length+12 ≤ u.commands ∧
    412*(l.ops x.val i).length+11 ≤ u.steps := by
  have a := x.property i
  constructor
  · refine (Nat.le_floor ?_).trans board.commands
    push_cast
    linarith only [a.1,l.header x.val i]
  · apply le_trans _ board.clock
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith only [a.2,l.work x.val i]

end Load

structure Layout (u : Board frame (b.controller n) ((h n)^2) (T n))
    {y : Display u.Input frame.Index (V n) (D n)} (p : Catalog y.Port frame.Index) where
  header : p.bits ≤ b.D n
  chip : Chip u
  rails : Link.Identity.Rails frame u.pins (T n)
  read : ∀ i x q w j, rails.owner j = i → ∀ t r,
    u.localPins i x q w (rails.pin j t r) = rails.letter j (x j t) r
  identity : ∀ i, 412*(rails.schedule i).length+12 ≤ u.commands ∧
    412*(rails.schedule i).length+11 ≤ u.steps
  load : p.Kept (b.E n) → Load u

namespace Layout
variable (a : Layout u p)

abbrev Choices := ∀ i, (a.load i).Choice

def allocate (h : Window b n) : a.Choices := fun i => (a.load i).choose h

def script (h : Window b n) (v : a.Choices) : Script p where
  room := (Nat.add_le_add_right a.header _).trans h.branch
  identity := blank u
  work i := (a.load i).output h (v i)

def plan (v : a.Choices) : Placement.Key p → Fin (T n) → List (Link.Op u.pins)
  | none => a.rails.schedule
  | some i => (a.load i).ops (v i).val

theorem bound (v : a.Choices) (k : Placement.Key p) (i : Fin (T n)) :
    412*(a.plan v k i).length+12 ≤ u.commands ∧
    412*(a.plan v k i).length+11 ≤ u.steps := by
  cases k with
  | none => exact a.identity i
  | some k => exact (a.load k).fits a.chip (v k) i

def processor (h : Window b n) (v : a.Choices) : Processor p where
  schedule := a.plan v
  limit := min ((u.commands-12)/412) ((u.steps-11)/412)
  count k i := by have := a.bound v k i; omega
  bits := h.image
  code := by
    have := a.identity ⟨0,Tpos⟩
    rw [show Product.cost 3 = 103 by decide]
    omega
  time := by
    have := a.identity ⟨0,Tpos⟩
    rw [show Product.cost 3 = 103 by decide]
    omega
  rom := a.chip.rom
  regs := a.chip.regs

end Layout
end Dispatch
end AtgCheck.Feedback.Bridge
