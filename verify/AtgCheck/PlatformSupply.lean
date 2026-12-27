import AtgCheck.PlatformCall
import AtgCheck.FeedbackBridgePipeline

/-! Generate a factory by taking one enabled invocation at a time.
The transition pays for newly emitted gates and occupied bits only. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

open AtgCheck.Probe AtgCheck.Probe.Dyadic Subdivision
open AtgCheck.TagRoute.Hardware
variable {k W l : ℕ} [NeZero k] [NeZero l] {P : Params} {K : Kit P k W l}
  {C : ClockFor K} {r : Series.Rate} {c : Config r} {b : Budget}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {D : ℕ → ℕ} {n L H m j : ℕ} {g : Geometry}
variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

namespace Platform
variable {a : Platform F b D n} {ready : c.Valid n} {rails : Rails c.A n (b.E n)}
  {x : Option a.archive.State}

structure Machine (a : Platform F b D n) (c : Config r) (g : Geometry)
    (ready : c.Valid n) (rails : Rails c.A n (b.E n)) (x : Option a.archive.State)
    (C : ClockFor K) (L H m : ℕ) where
  State : ℕ → Type
  value : ∀ i, State i → a.board.Input → a.frame.Index → ℝ
  cost : ∀ i, State i → ℕ
  occupied : ∀ i, State i → ℕ
  main : State 0
  raw : a.board.Input → a.frame.Index → ℚ
  first : ∀ p y, a.archive.program.value x p y = raw p y
  out : a.board.Input → a.frame.Index → ℚ
  stage : ∀ p y, value 0 main p y = out p y
  launch : ∀ p y, Islands.Reduction (2048*b.E n) (raw p y) (out p y)
  hardware : ℕ
  space : 2*(hardware:ℝ) ≤ c.hardware n
  initial : cost 0 main ≤ hardware * budget c.A r.a r.κ n (a.archive.program.size x) 0
  bits : occupied 0 main ≤ a.archive.program.bits x
  emit : ∀ i, i < ready.schedule.J →
    Enabled C L H m (ready.schedule.g i) (width r.κ (ready.schedule.g i)) →
    ∀ v : State i, ∃ w : State (i+1),
      cost (i+1) w ≤ cost i v + hardware * budget c.A r.a r.κ n (a.archive.program.size x) (i+1) ∧
      occupied (i+1) w ≤ occupied i v + c.L*(n+1) ∧
      Nonempty (TagRoute.Call.Protocol.Invocation k (ready.schedule.g i)
        (width r.κ (ready.schedule.g i)) a.frame.layout g
        (c.params rails (a.archive.program.size x) (Nat.cast_nonneg _)) i
        (value i v) (value (i+1) w))
  store : ∀ v : State ready.schedule.J, ∃ y,
    a.archive.program.value y = value _ v ∧ a.archive.program.size y ≤ cost _ v ∧
      a.archive.program.bits y ≤ occupied _ v

namespace Machine
variable (q : Machine a c g ready rails x C L H m)
  (on : ∀ i, i < ready.schedule.J →
    Enabled C L H m (ready.schedule.g i) (width r.κ (ready.schedule.g i)))

def advance (i : ℕ) (hi : i < ready.schedule.J) (v : q.State i) :=
  (q.emit i hi (on i hi) v).choose

include on in
def run : ∀ i, i ≤ ready.schedule.J → q.State i
  | 0, _ => q.main
  | i+1, hi => q.advance on i hi (run i (Nat.le_of_succ_le hi))

def charge (i : ℕ) := q.hardware * budget c.A r.a r.κ n (a.archive.program.size x) i

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem tally (i : ℕ) (hi : i ≤ ready.schedule.J) :
    q.cost i (q.run on i hi) ≤ ∑ z ∈ range (i+1), q.charge z ∧
    q.occupied i (q.run on i hi) ≤ a.archive.program.bits x + i*(c.L*(n+1)) := by
  induction i with
  | zero => simpa [run,charge] using And.intro q.initial q.bits
  | succ i ih =>
    have prev := ih (Nat.le_of_succ_le hi)
    have bill := (q.emit i hi (on i hi) (q.run on i (Nat.le_of_succ_le hi))).choose_spec
    rw [sum_range_succ,Nat.succ_mul,←Nat.add_assoc]
    exact ⟨bill.1.trans (Nat.add_le_add_right prev.1 _),
      bill.2.1.trans (Nat.add_le_add_right prev.2 _)⟩

include q on in
def compile : Factory a.archive.program a.frame.layout g c ready rails x where
  State _ := Unit
  value i _ := if h : i ≤ ready.schedule.J then q.value i (q.run on i h) else 0
  seed := ()
  initial p y := by
    rw [dif_pos (Nat.zero_le _),run,q.stage,q.first]
    exact Islands.bridge (q.launch p y).near
  advance _ _ _ := ()
  localStep i hi _ p := by
    rw [dif_pos hi.le,dif_pos (show i+1 ≤ ready.schedule.J from hi)]
    exact (q.emit i hi (on i hi) (q.run on i hi.le)).choose_spec.2.2.some.step p
  charge i _ := q.charge i
  hardware := q.hardware
  allowance := q.space
  gates _ _ _ := le_rfl
  release _ := (q.store (q.run on _ le_rfl)).choose
  finish _ := by
    rw [dif_pos le_rfl]
    exact (q.store _).choose_spec.1
  copy _ := (q.store _).choose_spec.2.2.trans (q.tally on _ le_rfl).2
  total _ _ _ := by
    apply ((q.store _).choose_spec.2.1.trans (q.tally on _ le_rfl).1).trans
    apply le_of_eq
    refine sum_congr rfl fun i hi => ?_
    rw [dif_pos (Nat.le_of_lt_succ (mem_range.mp hi))]

end Machine

theorem supply (a : Platform F b D n)
    (build : ∀ (ready : c.Valid n) (rails : Rails c.A n (b.E n)) x,
      (a.archive.program.size x:ℝ) ≤ Rate.startCap c.A n →
      a.archive.program.bits x ≤ j*(c.L*(n+1)^2) →
      (e c.A n:ℝ) ≤ a.archive.program.size x →
      Nonempty (Machine a c g ready rails x C L H m)) : a.Supply c g j C L H m := by
  intro ready rails on x hx bx he
  obtain ⟨q⟩ := build ready rails x hx bx he
  exact ⟨q.compile on⟩

end Platform
end AtgCheck.Feedback.Bridge
