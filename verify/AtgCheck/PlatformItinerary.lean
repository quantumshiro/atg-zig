import AtgCheck.PlatformNumerical

/-! A straight-line sequence of physical calls suffices. The launch,
machine states, and cumulative gate and occupancy counters are generated. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Platform
open OAI.NumberTheory.Transcendence TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical
open AtgCheck.Probe AtgCheck.Probe.Dyadic Subdivision
open AtgCheck.TagRoute.Hardware

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {b : Budget} {D : ℕ → ℕ} {n j k W l L H m : ℕ} {r : Series.Rate} {c : Config r}
  [NeZero k] [NeZero l] {P : Params} {K : Kit P k W l} {C : ClockFor K}
  {g : Geometry} {a : Platform F b D n} {ready : c.Valid n}
  {rails : Rails c.A n (b.E n)} {x : Option a.archive.State}

structure Itinerary (a : Platform F b D n) (c : Config r) (g : Geometry)
    (ready : c.Valid n) (rails : Rails c.A n (b.E n)) (x : Option a.archive.State)
    (k : ℕ) where
  value : ℕ → a.board.Input → a.frame.Index → ℝ
  begin : ∀ p y, value 0 p y = (a.archive.display x).initial (2048*b.E n) p y
  call : ∀ i, i < ready.schedule.J →
    Nonempty (TagRoute.Call.Protocol.Invocation k (ready.schedule.g i)
      (width r.κ (ready.schedule.g i)) a.frame.layout g
      (c.params rails (a.archive.program.size x) (Nat.cast_nonneg _)) i
      (value i) (value (i+1)))
  hardware : ℕ
  space : 2*(hardware:ℝ) ≤ c.hardware n
  final : ∃ y, a.archive.program.value y = value ready.schedule.J ∧
    a.archive.program.size y ≤ ∑ i ∈ range (ready.schedule.J+1),
      hardware * budget c.A r.a r.κ n (a.archive.program.size x) i
    ∧ a.archive.program.bits y ≤ a.archive.program.bits x + ready.schedule.J*(c.L*(n+1))

def Itinerary.machine (t : Itinerary a c g ready rails x k) (C : ClockFor K) (L H m : ℕ) :
    Machine a c g ready rails x C L H m where
  State _ := Unit
  value i _ := t.value i
  cost i _ := ∑ z ∈ range (i+1), t.hardware * budget c.A r.a r.κ n (a.archive.program.size x) z
  occupied i _ := a.archive.program.bits x + i*(c.L*(n+1))
  main := ()
  raw p y := Dyadic.scaled (V n ^ 3) ((a.archive.display x).numerator p y)
  first := (a.archive.display x).rational
  out := (a.archive.display x).initial (2048*b.E n)
  stage := t.begin
  launch := (a.archive.display x).launch (Nat.mul_pos (by decide : 0 < 2048) (b.Epos n))
  hardware := t.hardware
  space := t.space
  initial := by simp
  bits := by simp
  emit i hi _ _ := ⟨(),by rw [sum_range_succ],by rw [Nat.succ_mul,←Nat.add_assoc],t.call i hi⟩
  store _ := t.final

theorem sources (a : Platform F b D n) (route : Covers C r.κ L H m n)
    (build : ∀ (ready : c.Valid n) (rails : Rails c.A n (b.E n)) x,
      (a.archive.program.size x:ℝ) ≤ Rate.startCap c.A n →
      a.archive.program.bits x ≤ j*(c.L*(n+1)^2) →
      (e c.A n:ℝ) ≤ a.archive.program.size x →
      (∀ i, i < ready.schedule.J →
        Enabled C L H m (ready.schedule.g i) (width r.κ (ready.schedule.g i))) →
      Nonempty (Itinerary a c g ready rails x k)) :
    a.Sources c g j C L H m := by
  intro ready rails x size bits high
  obtain ⟨t⟩ := build ready rails x size bits high (fun _ hi => route _ (ready.schedule.running hi))
  exact ⟨t.machine C L H m⟩

end AtgCheck.Feedback.Bridge.Platform
