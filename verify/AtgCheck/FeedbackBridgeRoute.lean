import AtgCheck.FeedbackBridgeLoss

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! One fixed main graph. The exterior argument gives the selected
routing, source, firmware and accelerator descriptor. It leaves the
two copies of the long word inside the graph. -/
variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  (u : Board frame s d t)

structure Output where
  firmware : u.Firmware
  length : ℕ
  room : length ≤ s.limit
  block : s.Q ∣ length
  transfer : Equiv.Perm (Fin (16*s.limit))
  perm : Equiv.Perm frame.Index
  stays : frame.layout.Local frame.layout perm

namespace Output
variable {u} (o : Output u)
def tape : Tape o.length := ⟨s.limit,16*s.limit,o.room,by omega⟩

def routed (q : Word d) (x : Word (16*s.limit)) : u.Input :=
  (o.firmware,q,x ∘ o.transfer)

def pin (q : Word d) (x : Word o.length) := o.routed q (o.tape.encode x)
end Output

structure Book where
  Key : Type
  [finite : Fintype Key]
  label : Key ↪ Code s.m
  exponent : Key → ℤ
  shift : ∀ i, |exponent i| ≤ (100*s.E:ℤ)
  output : Key → Output u
attribute [instance] Book.finite

namespace Book
variable {u} (e : Book u)

def run (q : Word d) : Controller frame.layout u.Input s where
  Label := e.Key
  code := e.label
  exponent := e.exponent
  shift := e.shift
  length i := (e.output i).length
  room i := (e.output i).room
  block i := (e.output i).block
  perm i := (e.output i).perm
  stays i := (e.output i).stays
  pin i := (e.output i).pin q

/-- A partial function on raw selector words. No old pair is used
to choose a row. -/
def read (w : Code s.m) : Option e.Key :=
  if h : w ∈ Set.range e.label then some h.choose else none

theorem accepts (w : Code s.m) (i : e.Key) :
    e.read w = some i ↔ e.label i=w := by
  unfold read
  split
  next h => rw [Option.some.injEq,←e.label.injective.eq_iff,h.choose_spec,eq_comm]
  next h => simp [show e.label i ≠ w from fun a => h ⟨i,a⟩]

end Book

namespace Display
variable {u} (y : Display u.Input frame.Index v D)

abbrev Port := Output u × Word d × y.a.Desc

def term (i : y.a.Desc) (p : u.Input) (x : frame.Index) := (y.integer i p x).choose

def contribution (r : y.Port) (w : Word (16*s.limit)) (x : frame.Index) :=
  y.term r.2.2 (r.1.routed r.2.1 w) (r.1.perm x)

def graph (r : y.Port) (x : frame.Index) :=
  ∑ w ∈ univ.filter r.1.tape.valid, y.contribution r w x

def main (e : Book u) (q : Word d) : Main (e.run q) y.a y.Port where
  pins p := (e.output p.1,q,p.2)
  graph r x := (y.graph r x:ℝ)
  wired i j w x := (y.contribution (e.output i,q,j) w x:ℝ)
  internal i j x := by
    rw [graph,Int.cast_sum]
    rfl
  legal i j w x := (y.integer _ _ _).choose_spec.symm

end Display

end Bridge
end AtgCheck.Feedback
