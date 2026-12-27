import AtgCheck.FeedbackBridgeUniform
import AtgCheck.TagRouteDescent

/-! Construct a descent from local height transitions on one shared
state. In particular, the next graph cannot depend on the nonrail input.
Only local hardware and occupancy increments are charged. -/
noncomputable section
namespace AtgCheck.StageDescent.Series
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter Finset
open scoped Classical
variable {F S I X : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Finite X]
  {r : Rate} {c : Config r} {n E j : ℕ} {L : Layout F X} {g : Geometry}
  {s : Program S I X}

structure Factory (s : Program S I X) (L : Layout F X) (g : Geometry)
    (c : Config r) (h : c.Valid n) (rails : Rails c.A n E) (x : S) where
  State : ℕ → Type
  value : ∀ i, State i → I → X → ℝ
  seed : State 0
  initial : ∀ z u, Close (2048*E) (2048*E) (s.value x z u) (value 0 seed z u)
  advance : ∀ i, i < h.schedule.J → State i → State (i+1)
  localStep : ∀ i hi v z,
    StageDescent.Step L g (c.params rails (s.size x) (Nat.cast_nonneg _))
      i (value i v z) (value (i+1) (advance i hi v) z)
  charge : ∀ i, State i → ℕ
  hardware : ℕ
  allowance : 2*(hardware:ℝ) ≤ c.hardware n
  gates : ∀ i v, i ≤ h.schedule.J → charge i v ≤
    hardware * budget c.A r.a r.κ n (s.size x) i
  release : State h.schedule.J → S
  finish : ∀ v, s.value (release v) = value h.schedule.J v
  copy : ∀ v, s.bits (release v) ≤ s.bits x + h.schedule.J * (c.L*(n+1))
  total : ∀ v : ∀ i, i ≤ h.schedule.J → State i,
    v 0 (Nat.zero_le _) = seed →
    (∀ i (hi : i+1 ≤ h.schedule.J), v (i+1) hi = advance i hi (v i (Nat.le_of_succ_le hi))) →
    s.size (release (v _ le_rfl)) ≤ ∑ i ∈ range (h.schedule.J+1),
      if hi : i ≤ h.schedule.J then charge i (v i hi) else 0

namespace Factory
variable {h : c.Valid n} {rails : Rails c.A n E} {x : S}
  (a : Factory s L g c h rails x)

def state : ∀ i, i ≤ h.schedule.J → a.State i
  | 0, _ => a.seed
  | i+1, hi => a.advance i hi (state i (Nat.le_of_succ_le hi))

def output := a.release (a.state _ le_rfl)

def path (z : I) :
    Run L g (c.params rails (s.size x) (Nat.cast_nonneg _)) h.schedule.J
      (s.value x z) (s.value a.output z) where
  value i := if hi : i ≤ h.schedule.J then a.value i (a.state i hi) z else 0
  initial u := by rw [dif_pos (Nat.zero_le _)]; exact a.initial z u
  step i hi := by
    rw [dif_pos hi.le,dif_pos (show i+1 ≤ h.schedule.J from hi)]
    exact a.localStep i hi (a.state i hi.le) z
  done := by rw [dif_pos le_rfl, output, a.finish]

theorem size : (s.size a.output:ℝ) ≤
    c.hardware n * budget c.A r.a r.κ n (s.size x) h.schedule.J := by
  let f := fun i => if hi : i ≤ h.schedule.J then a.charge i (a.state i hi) else 0
  have hcost : s.size a.output ≤ 2*a.hardware * budget c.A r.a r.κ n (s.size x) h.schedule.J :=
    (a.total a.state rfl (fun _ _ => rfl)).trans (volume.total' (f:=f) (fun i hi => by
      rw [show f i = _ from dif_pos hi]
      exact a.gates i _ hi))
  exact (Nat.cast_le (α:=ℝ) |>.mpr hcost).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_right a.allowance (Nat.cast_nonneg _))

theorem occupancy : s.bits a.output ≤ s.bits x + c.L*(n+1)^2 := by
  apply (a.copy _).trans
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_right _ h.count).trans_eq (by ring)

end Factory

def Config.Local (c : Config r) (s : Program S I X) (L : Layout F X) (g : Geometry)
    (h : c.Valid n) (rails : Rails c.A n E) (j : ℕ) :=
  ∀ x, (s.size x:ℝ) ≤ Rate.startCap c.A n → s.bits x ≤ j*(c.L*(n+1)^2) →
    (e c.A n:ℝ) ≤ s.size x → Nonempty (Factory s L g c h rails x)

theorem Config.Local.builds {h : c.Valid n} {rails : Rails c.A n E}
    (supply : c.Local s L g h rails j) : c.Builds s L g h rails j := by
  intro x hx hb he
  obtain ⟨a⟩ := supply x hx hb he
  exact ⟨a.output,a.size,a.occupancy,fun i => ⟨a.path i⟩⟩

end AtgCheck.StageDescent.Series
