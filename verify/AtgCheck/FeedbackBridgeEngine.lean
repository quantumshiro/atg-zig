import AtgCheck.FeedbackBridgeRouted

/-! The code generators provide the same universal execution interface.
The constructors only ask for local predicates, before running a RAM. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  {u : Board frame s d t} {y : Display u.Input frame.Index v D}
  {p : Catalog y.Port frame.Index}


inductive Engine (s : Script p) where
  | projected {l n : ℕ} (r : Decoder p l n) (a : Placement (r.boot s)) (h : r.Consistent a)
  | routed (r : Processor p) (h : r.Routed s)
  | product (r : Processor p) (a : Placement (r.boot s)) (h : r.localRules a)

namespace Engine
variable {script : Script p}

def boot : Engine script → Boot p
  | .projected r _ _ => r.boot script
  | .product r _ _ => r.boot script
  | .routed r _ => r.boot script

def code : Engine script → Word d
  | .projected r a _ => r.program a
  | .product r _ _ => Dictionary.program r.bits
  | .routed r _ => r.binary

theorem universal (e : Engine script) :
    ∀ q, Loaded (e.boot.system.run e.boot.system.advice e.code q) (e.boot.system.plan q)
      q u.devices := by
  cases e with
  | projected r a h => exact r.universal a h
  | product r a h => exact r.universal a h
  | routed _ h => exact h.universal

theorem self (e : Engine script) :
    (e.boot.system.controller e.code).Z (network u.devices) =
      frame.Y ℝ + (e.boot.system.plan e.code).reduced :=
  (e.universal e.code).exact

end Engine
end AtgCheck.Feedback.Bridge
