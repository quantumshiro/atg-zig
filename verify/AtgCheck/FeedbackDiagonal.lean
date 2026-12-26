import AtgCheck.FeedbackSelf

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! The diagonal argument on the existing frame. Neither comparison
depends on which read-only program is eventually chosen. -/

namespace System
variable {A X B F : Type} {L : Layout F X} {s : Size} {V d D : ℕ}
variable {a : Accelerator A X V} {δ width : ℝ}
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem diagonal [Finite X] (f : System L s a B d) {v : A → X → ℝ} {I : X → ℝ}
    (law : Laws (Frame.cost L) width)
    (save : ∀ t, Saved (Frame.cost L) s.E D δ (v t) (a.value t))
    (room : s.bits ≤ 800*s.E) (gap : width*s.bits ≤ δ/2*s.E)
    (second : ∀ u, (f.plan u).Compression)
    (controller : ∃ code, f.Implements code v I) :
    ∃ C, Frame.cost L C ((2-δ/2)*s.E) ∧
      (∀ x, Grid 2 (-((D+100*s.E:ℕ):ℤ)) (C x)) ∧
      ∀ x, Close (20*s.E) (18*s.E) (I x) (C x) := by
  obtain ⟨code,h⟩ := controller
  exact recover ((f.controller code).cheap law save room gap)
    ((f.plan code).compressed (second code)) (f.self h)

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
variable {b : Bundle F}

/-- A quantitative obstruction with the exact logarithmic loss. -/
theorem loss (flat : AdmitsRationalPrice F) (op : Opposite F b)
    (num : s.E = Fintype.card b.J) {a : Accelerator A b.Index V}
    (f : System b.layout s a B d) {v : A → b.Index → ℝ}
    (save : ∀ t, Saved (Frame.cost b.layout) s.E D δ (v t) (a.value t))
    (room : s.bits ≤ 800*s.E) (gap : Poles.ceiling F*s.bits ≤ δ/2*s.E)
    (second : ∀ u, (f.plan u).Compression)
    (controller : ∃ code, f.Implements code v (b.Y ℝ)) :
    δ/2*s.E ≤ max 2 (6 * W b.sites) * Poles.overhead (D+100*s.E:ℕ) s.E := by
  have g := (mul_le_mul_of_nonneg_right (Poles.width op) (Nat.cast_nonneg s.bits)).trans gap
  obtain ⟨C,pay,grid,near⟩ := f.diagonal (Frame.laws (Bundle.On.supp b.on_sites)) save room g
    second controller
  exact (show δ/2*s.E = 2*s.E - (2-δ/2)*s.E by ring).le.trans
    (coordinate flat op s.pos num grid near pay)

/-- With D+100E ≤ E² and fixed positive saving, the two compression
interfaces and this implementation cannot coexist for large E. -/
theorem impossible (flat : AdmitsRationalPrice F) (hp : 0 < δ) :
    ∃ N : ℕ, ∀ (s : Size) (D : ℕ), N ≤ s.E → D+100*s.E ≤ s.E^2 →
    s.bits ≤ 800*s.E → Poles.ceiling F*s.bits ≤ δ/2*s.E →
    ∀ b : Bundle F, Opposite F b → s.E = Fintype.card b.J →
    ∀ {A B : Type} {d V : ℕ} (a : Accelerator A b.Index V)
      (f : System b.layout s a B d) (v : A → b.Index → ℝ),
    (∀ t, Saved (Frame.cost b.layout) s.E D δ (v t) (a.value t)) →
    (∀ u, (f.plan u).Compression) →
    (∃ code, f.Implements code v (b.Y ℝ)) → False := by
  obtain ⟨n,hn⟩ := obstruction flat
  obtain ⟨r,hr⟩ := exists_nat_gt ((4:ℝ)/δ^2)
  refine ⟨max n r,?_⟩
  intro s D large small room gap b op num A B d V a f v save second controller
  have g := (mul_le_mul_of_nonneg_right (Poles.width op) (Nat.cast_nonneg s.bits)).trans gap
  obtain ⟨C,pay,grid,near⟩ := f.diagonal (Frame.laws (Bundle.On.supp b.on_sites)) save room g
    second controller
  have l := hn s.E (le_trans (le_max_left ..) large) _ small b op num C grid near _ pay
  have k := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp
    (hr.trans_le (by exact_mod_cast (le_max_right n r).trans large : (r:ℝ) ≤ s.E))
  have t : Real.sqrt s.E ≤ δ/2*s.E := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only
      [mul_le_mul_of_nonneg_right k.le (Nat.cast_nonneg s.E)]⟩
  linarith only [l,t]

end System
end AtgCheck.Feedback
