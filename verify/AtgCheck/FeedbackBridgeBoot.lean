import AtgCheck.FeedbackBridgeView
import AtgCheck.FeedbackBridgeLookupSize

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! The controller program and the supplied source are distinct.
The program selects a bank of processor images. The supplied
source is copied into the common initialization input. The route,
exponents, time budgets and selector tests are set independently
of the source. -/
variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  {u : Board frame s d t} {y : Display u.Input frame.Index v D}
  {p : Catalog y.Port frame.Index}

namespace Board
variable (u)

def source (x : Word u.pins) : Word d := fun i =>
  x (Fin.natAdd u.rails (Fin.castAdd u.bucket i))

theorem supplied (i : Fin t) (x : frame.Index) (q : Word d)
    (w : Word (16*s.limit)) : u.source (u.localPins i x q w) = q := by
  ext j
  simp [source,localPins]

end Board

namespace Output
variable (o : Output u)

def visible (q : Word d) (i : Fin t) (x : frame.Index) (z : Word o.length) :=
  u.localPins i (o.perm x) q ((o.tape.encode z) ∘ o.transfer)

theorem source (q : Word d) (i : Fin t) (x : frame.Index) (z : Word o.length) :
    u.source (o.visible q i x z) = q := u.supplied ..

end Output

abbrev Catalog.Bank (p : Catalog y.Port frame.Index) :=
  Option (p.Kept s.E) → u.Firmware

def Script.install (r : Script p) (f : p.Bank) : Script p where
  room := r.room
  identity := f none
  work i := {r.work i with firmware := f (some i)}

structure Boot (p : Catalog y.Port frame.Index) where
  base : Script p
  decode : Word d → p.Bank

namespace Boot
variable (b : Boot p)

def draw (program : Word d) := b.base.install (b.decode program)
def emit (program src : Word d) :=
  (b.draw program).book.run (Copy.output (Copy.program d) src)
def main (q : Word d) := y.main (b.draw q).book q
def plan (q : Word d) := p.plan (b.main q)
def system : System frame.layout s y.a y.Port d where
  Advice := Boot p
  advice := b
  run e prog src := e.emit prog src
  main q := y.main (b.draw q).book (Copy.output (Copy.program d) q)
  plan q := p.plan (y.main (b.draw q).book (Copy.output (Copy.program d) q))

theorem executes (program q : Word d) :
    b.system.run b.system.advice program q = (b.draw program).book.run q :=
  congrArg (b.draw program).book.run (Copy.copies q)

theorem accepts (program : Word d) (z : Code s.m) (i : Option (p.Kept s.E)) :
    (b.draw program).book.read z = some i ↔ p.label s.E b.base.room i = z :=
  (b.draw program).book.accepts z i

theorem comparison {z : ℕ} (h : y.Reduced p z) (hv : 100*s.E+v^3 ≤ v^4)
    (q : Word d) (x : frame.Index) :
    Close z z (∑ j ∈ Icc (-((v:ℤ)^4)) ((v:ℤ)^4),
      (2:ℝ)^j * (b.system.main q).exterior j (b.system.main q).graph x)
      ((b.system.plan q).total x) :=
  h.comparison hv (b.draw q).book (Copy.output (Copy.program d) q) x

end Boot

end Bridge
end AtgCheck.Feedback
