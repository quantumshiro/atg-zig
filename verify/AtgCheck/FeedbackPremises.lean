import AtgCheck.FeedbackLoaded

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series

/-! A precise interface for the diagonal argument. The acceleration
bound is on individual nonrail assignments. The second compressor
provides pre-truncation estimates. A fixed program is checked at
individual factors against arbitrary read-only input bits. -/

structure Premises (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : Budget) (u n : ℕ) (δ loss : ℝ) where
  A : Type
  B : Type
  frame : Bundle F
  axes : Opposite F frame
  count : b.E n = Fintype.card frame.J
  devices : Devices A frame (T n)
  accelerator : Accelerator A frame.Index (V n)
  system : System frame.layout (b.controller n) accelerator B ((h n)^2)
  saving : ∀ t, Saved (Frame.cost frame.layout) (b.E n) (e b.A n*H u n) δ
    (network devices t) (accelerator.value t)
  comparison : ∀ q x, Close (b.z n) (b.z n)
    (∑ j ∈ Icc (-((V n:ℤ)^4)) ((V n:ℤ)^4),
      (2:ℝ)^j * (system.main q).exterior j (system.main q).graph x) ((system.plan q).total x)
  paths : ∀ q x, ((system.plan q).pathCount x:ℝ) ≤ (2:ℝ)^(b.X n + loss)
  execute : ∃ p, ∀ q, Loaded (system.run system.advice p q) (system.plan q) q devices

namespace Premises
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {b : Budget} {u n : ℕ} {δ cost : ℝ} (r : Premises F b u n δ cost)

theorem substitute :
    ∃ p, (r.system.controller p).Z (network r.devices) =
      r.frame.Y ℝ + (r.system.plan p).reduced := by
  obtain ⟨p,e⟩ := r.execute
  exact ⟨p,(e p).exact⟩

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

theorem diagonal (flat : AdmitsRationalPrice F) (room : (b.controller n).bits ≤ 800*b.E n)
    (gap : Poles.ceiling F*(b.controller n).bits ≤ δ/2*b.E n)
    (second : ∀ q, (r.system.plan q).Compression) :
    δ/2*b.E n ≤ max 2 (6*Poles.ceiling F)*Poles.overhead (b.grid u n) (b.E n) := by
  obtain ⟨p,eq⟩ := r.substitute
  have g := (mul_le_mul_of_nonneg_right (Poles.width r.axes)
    (Nat.cast_nonneg (b.controller n).bits)).trans gap
  have law := Frame.laws (Bundle.On.supp r.frame.on_sites)
  have t := (r.system.controller p).cheap law r.saving room g
  obtain ⟨C,pay,grid,near⟩ := recover t ((r.system.plan p).compressed (second p)) eq
  have bar := coordinate flat r.axes (b.Epos n) r.count grid near pay
  have h := max_le_max (le_refl (2:ℝ))
    (mul_le_mul_of_nonneg_left (Poles.width r.axes) (by norm_num : (0:ℝ) ≤ 6))
  have k := (Poles.logs (Nat.cast_nonneg (α:=ℝ) (b.grid u n))
    (Nat.cast_pos.mpr (b.Epos n))).trans' zero_le_one
  exact (show δ/2*b.E n = 2*b.E n-(2-δ/2)*b.E n by ring).le.trans
    (bar.trans (mul_le_mul_of_nonneg_right h k))

end Premises
end AtgCheck.Feedback
