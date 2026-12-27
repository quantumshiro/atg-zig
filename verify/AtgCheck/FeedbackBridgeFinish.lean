import AtgCheck.FeedbackBridgeDecoder

/-! The side graph, public selectors, and firmware are fixed before the
universal quantifier on read-only inputs. Construct all four fields of
the diagonal criterion from local estimates. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {frame : Bundle F} {b : Budget} {n : ℕ} {D : ℕ → ℕ}
  {board : Board frame (b.controller n) ((h n)^2) (T n)}
  {y : Display board.Input frame.Index (V n) (D n)}

structure Installation (b : Budget) (n : ℕ)
    {board : Board frame (b.controller n) ((h n)^2) (T n)}
    (y : Display board.Input frame.Index (V n) (D n)) where
  catalog : Catalog y.Port frame.Index
  capacity : Bounded b n catalog
  reduced : y.Reduced catalog (b.z n)
  script : Script catalog
  inputs : ℕ
  classes : ℕ
  decoder : Decoder catalog inputs classes
  wiring : Placement (decoder.boot script)
  consistent : decoder.Consistent wiring

namespace Installation
variable (r : Installation (D:=D) b n y)

def cpu := (r.decoder.boot r.script).system

def code := r.decoder.program r.wiring

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem identity : (r.cpu.controller r.code).Z (network board.devices) =
    frame.Y ℝ + (r.cpu.plan r.code).reduced :=
  r.decoder.self r.wiring r.consistent

def premises (a : b.Admits n) (room : b.D n+1 ≤ b.m n)
    (op : Opposite F frame) (count : b.E n = Fintype.card frame.J)
    {u : ℕ} {δ : ℝ}
    (save : ∀ i, Saved (Frame.cost frame.layout) (b.E n) (e b.A n*H u n) δ
      (network board.devices i) (y.a.value i)) : Premises F b u n δ (allowance b D n) where
  A := board.Input
  B := y.Port
  frame := frame
  axes := op
  count := count
  devices := board.devices
  accelerator := y.a
  system := r.cpu
  saving := save
  comparison := (r.decoder.boot r.script).comparison r.reduced a.old
  paths q x := r.capacity.cost room y.short (r.cpu.main q) x
  execute := ⟨r.code,r.decoder.universal r.wiring r.consistent⟩

end Installation
end AtgCheck.Feedback.Bridge
