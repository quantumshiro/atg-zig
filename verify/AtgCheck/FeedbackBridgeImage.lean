import AtgCheck.FeedbackBridgePlacement

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! Processor firmware is generated from bounded circuit syntax.
The Boolean test is on individual pin words before loading the
firmware. There is no assumption on the output of a signed CPU. -/
variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  {u : Board frame s d t} {y : Display u.Input frame.Index v D}
  {p : Catalog y.Port frame.Index}

open Placement

structure Image (p : Catalog y.Port frame.Index) where
  gates : Key p → Fin t → Circuit u.pins
  fits : ∀ k i, u.Capacity (gates k i)

namespace Image
variable (e : Image p)

def firmware : p.Bank := fun k i => u.make (e.gates k i) (e.fits k i)

theorem compiled (k : Key p) (i : Fin t) (w : Word u.pins) :
    u.amount (e.firmware k i) w = (e.gates k i).answer w := u.works ..

end Image

namespace Placement
variable {b : Boot p} (a : Placement b)

def Good (e : Image p) := ∀ k i w, (e.gates k i).answer w = a.charge k i w

def lookup (h : u.Room) : Image p where
  gates k i := Lookup.table (a.charge k i)
  fits k i := u.lookup h (a.charge k i)

theorem computed (h : u.Room) : a.Good (a.lookup h) :=
  fun k i _ => Lookup.works _ _ (a.unit k i)

theorem rewired {e : Image p} (h : a.Good e) (k : Key p) (i : Fin t)
    (x : frame.Index) (q : Word d) (w : Word (16*s.limit)) :
    u.devices i (e.firmware k,q,w) x = (a.charge k i (u.localPins i x q w):ℝ) := by
  simp only [Board.devices,e.compiled,h k i]

theorem first {e : Image p} (h : a.Good e) (q : Word d) (i : Fin t) (x : frame.Index)
    (z : Word 0) :
    u.devices i ((b.base.install e.firmware).first.pin q z) x =
      equalityTest a.owner i x :=
  (a.rewired h none i x q _).trans (u.identity a.owner a.assigned i x q _)

theorem work {e : Image p} (h : a.Good e) (q : Word d) (k : p.Kept s.E)
    (i : Fin t) (x : frame.Index) (z : Word (b.base.work k).length) :
    u.devices i (((b.base.install e.firmware).work k).pin q z) ((b.base.work k).perm x) =
      (a.cluster q k).worker.value i x z :=
  (a.rewired h (some k) i _ q _).trans (a.job q k i x z)

end Placement

end Bridge
end AtgCheck.Feedback
