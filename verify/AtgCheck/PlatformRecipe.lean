import AtgCheck.PlatformLoopPlan
import AtgCheck.PlatformSample

/-! A port-independent recipe for the allocator. Every retained job
is evaluated on the same physical pins for all inputs and scripts. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch.Loopback.Plan
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Finset
open scoped Classical

variable {b : Budget} {D A : ℕ → ℕ} {n : ℕ} {F : Type} {frame : Bundle F}
  {u : Board frame (b.controller n) ((h n)^2) (T n)}
  (p : Plan b A n) (y : Display u.Input frame.Index (V n) (D n))

structure Recipe (p : Plan b A n) (y : Display u.Input frame.Index (V n) (D n)) where
  catalog : Catalog y.Port frame.Index
  capacity : Bounded b n catalog
  pass : Passes y.graph catalog (V n) (b.m n+1+y.a.bits) (b.z n)
  room : ∀ k : catalog.Kept (b.E n), (catalog.jobs k.val).graph.bits +
    (2*catalog.ranks y.a+1) ≤ Socket.span b A n
  gates : ∀ k : catalog.Kept (b.E n), (catalog.jobs k.val).Job → List (Link.Op u.pins)
  count : ∀ k, ∑ i, (gates k i).length ≤ catalog.ranks y.a+1
  gate : ∀ k (port : y.Port) x (o : Output u) (w : Word o.length)
    (owner : (catalog.jobs k.val).Job → Fin (T n)) r i,
    Product.scores (o.visible port.2.1 (owner i) x w) (gates k i) =
      (catalog.jobs k.val).eval i port x r

variable {y}

def fromSample (p : Plan b D n) (s : Sample (D:=D) y) : Recipe (D:=D) p y where
  catalog := binary y p.adm
  capacity := ⟨p.header,traffic y p.adm⟩
  pass := (pass y p.adm).some
  room k := by
    apply le_trans _ (Socket.enough b D n)
    change 0+(2*((4*h n+2+(4*h n+2))+1+y.a.bits+1)+1) ≤ _
    have := y.short
    unfold Socket.rows
    omega
  gates k := BitTask.gates (s.op p.adm k)
  count k := by
    change (∑ j : Option Unit, (BitTask.gates (s.op p.adm k) j).length) ≤ _
    simp [Fintype.sum_option,BitTask.gates]
  gate k port x o w owner r := BitTask.score (digit y p.adm k) port x r (s.op p.adm k)
    (fun i => o.visible port.2.1 (owner i) x w)
    (s.test p.adm k port x o (owner (some ())) w)

end AtgCheck.Feedback.Bridge.Dispatch.Loopback.Plan
