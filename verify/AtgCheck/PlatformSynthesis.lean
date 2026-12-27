import AtgCheck.PlatformGuards
import AtgCheck.PlatformItinerary
import AtgCheck.PlatformCapacity

/-! Connect the generated bit tasks and their truth tables to the
actual second pass on the RAM board. Physical bus placement and the
shared schedule remain obligations on that board. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical

variable {F : Type} {frame : Bundle F} {b : Budget} {n : ℕ} {D : ℕ → ℕ}
  {u : Board frame (b.controller n) ((h n)^2) (T n)}
  {y : Display u.Input frame.Index (V n) (D n)} {adm : b.Admits n}

namespace Dispatch

def digit (y : Display u.Input frame.Index (V n) (D n)) (adm : b.Admits n)
    (k : (binary y adm).Kept (b.E n)) (p : y.Port) (x : frame.Index) : Bool :=
  (Dyadic.number y.graph n (b.z n) k.val.1.val p x).toNat.testBit k.val.2.val

variable {a : Layout u (binary y adm)} {h₀ : Window b n} {v : a.Choices}
  {q : Word ((h n)^2)} {k : (binary y adm).Kept (b.E n)}

structure Site (a : Layout u (binary y adm)) (h₀ : Window b n) (v : a.Choices)
    (q : Word ((h n)^2)) (k : (binary y adm).Kept (b.E n)) where
  wires : Link ((((a.processor h₀ v).boot (a.script h₀ v)).draw q).book.run q)
    y.a (BitTask.read (digit y adm k)) ((a.script h₀ v).work k).length (T n)
  Rule : Type
  [rules : Fintype Rule]
  addresses : wires.Addresses ((binary y adm).old k.val) (((a.script h₀ v).work k).visible q) Rule
  pins : Fin 3 → Fin u.pins

attribute [instance] Site.rules

namespace Site
variable (s : Site a h₀ v q k)

abbrev Event := {e : frame.Index × Word ((a.script h₀ v).work k).length ×
    Main.Pair ((((a.processor h₀ v).boot (a.script h₀ v)).draw q).book.run q) y.a //
    s.wires.Good ((binary y adm).old k.val) e.1 e.2.1 e.2.2}

def input (e : s.Event) :=
  ((a.script h₀ v).work k).visible q (s.wires.owner (some ())) e.val.1 e.val.2.1

def want (e : s.Event) :=
  digit y adm k ((((a.processor h₀ v).boot (a.script h₀ v)).main q).pins e.val.2.2) e.val.1 = true

def op := BitTask.gate s.input s.want s.pins

def schedule := s.addresses.fields.schedule (Link.Distribute.worker s.wires.owner (BitTask.gates s.op))

def tests (known : BitTask.Determines s.input s.want s.pins)
    (code : a.plan v (some k) = s.schedule) : a.Tests h₀ v q k where
  wires := s.wires
  Rule := s.Rule
  fields := s.addresses.fields
  gates := BitTask.gates s.op
  schedule := code
  gate x z r good := BitTask.score (digit y adm k) _ x _ s.op
    (fun j => ((a.script h₀ v).work k).visible q (s.wires.owner j) x z)
    (by
      refine ((BitTask.gate_iff _ _ _).mp known ⟨(x,z,r),good⟩).trans ?_
      unfold want
      congr 1)

end Site

structure Wiring (y : Display u.Input frame.Index (V n) (D n)) (adm : b.Admits n) where
  layout : Layout u (binary y adm)
  site : ∀ h₀ v q k, Site layout h₀ v q k
  readable : ∀ h₀ v q k, let s := site h₀ v q k
                         BitTask.Determines s.input s.want s.pins
  scheduled : ∀ h₀ v q k, layout.plan v (some k) = (site h₀ v q k).schedule

def Wiring.second (w : Wiring y adm) : Second (D:=D) b n y where
  catalog := binary y adm
  traffic := traffic y adm
  pass := (pass y adm).some
  placement := w.layout
  tests h v q k := ⟨(w.site h v q k).tests (w.readable h v q k) (w.scheduled h v q k)⟩

end Dispatch

namespace Platform
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {r : Series.Rate} {c : Config r} {j z : ℕ}

theorem targets (a : Platform F b D n) (h : b.Admits n)
    (w : ∀ i, a.Fits c j z (some i) → Nonempty (Dispatch.Wiring (a.archive.graph i) h)) :
    a.Targets c j z :=
  fun i fit => ⟨(w i fit).some.second⟩

end Platform
end AtgCheck.Feedback.Bridge
