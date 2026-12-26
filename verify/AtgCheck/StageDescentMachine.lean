import AtgCheck.StageDescentBounds

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

open AtgCheck.Transfer.Growth
namespace Series

/-! Expose the interface to §§10–13 one layer at a time. The
construction supplies the signed path tables and the discarded-cell
restrictions. It need supply no global approximation or saving. -/

variable {r : Rate} {S I X F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [Finite X]

namespace Config
variable (c : Config r) {n E : ℕ}

def Builds (s : Program S I X) (L : Layout F X) (g : Geometry) (h : c.Valid n)
    (rails : Rails c.A n E) (j : ℕ) :=
  ∀ x, (s.size x:ℝ) ≤ Rate.startCap c.A n → s.bits x ≤ j*(c.L*(n+1)^2) →
    (e c.A n:ℝ) ≤ s.size x →
      ∃ y, (s.size y:ℝ) ≤ c.hardware n *
        budget c.A r.a r.κ n (s.size x) h.schedule.J ∧
        s.bits y ≤ s.bits x+c.L*(n+1)^2 ∧
        ∀ i, Nonempty (Run L g (c.params rails (s.size x) (Nat.cast_nonneg _))
          h.schedule.J (s.value x i) (s.value y i))

/-- Lemma 14.1 with a common grid exponent e h^u, independently of
the stage, descriptor, pin assignment and number of descents j. -/
theorem descent :
    ∃ u : ℕ, ∀ᶠ n in atTop, ∀ (h : c.Valid n) (E : ℕ) (rails : Rails c.A n E)
      (j : ℕ) (s : Program S I X) (L : Layout F X) (g : Geometry) (width : ℝ),
      Laws (Frame.cost L) width → c.Builds s L g h rails j →
        s.Step r (c.limits u n E) c.A n j (Frame.cost L) ((2-g.delta)*E) := by
  obtain ⟨u,hu⟩ := c.denom
  refine ⟨u,?_⟩
  filter_upwards [hu,e_lower c.A,size c.cost r.pos c.growth c.A c.b r.a]
    with n bit small cost
  intro h E rails j s L g width law build x hx bx high
  obtain ⟨y,hy,by',steps⟩ := build x hx bx (r.target_low.trans high.le)
  refine ⟨y,hy.trans (cost h _ (Nat.cast_nonneg _) _ le_rfl),by',fun i => ?_⟩
  obtain ⟨s'⟩ := steps i
  exact ⟨(s'.descent law (h.losses (small.trans rails.lower))).weaken
    le_rfl le_rfl (bit h E rails _ (Nat.cast_nonneg _) hx)
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left h.count _))⟩

end Config
end Series

/-- Theorem 9.1 on one nonrail assignment. -/
def Saved {X : Type} (P : Price X) (E B : ℕ) (d : ℝ) (x y : X → ℝ) :=
  ∃ C G L : X → ℝ, x-y = C+G+L ∧ P C ((2-d)*E) ∧
    (∀ u, Grid 2 (-(B:ℤ)) (C u)) ∧ (∀ u, Grid 2 (1000*E:ℤ) (G u)) ∧
    ∀ u, ‖L u‖ ≤ ((2:ℝ)^(1000*E))⁻¹

theorem Change.save {X : Type} {P : Price X} {E B d : ℕ} {δ W : ℝ} {x y : X → ℝ}
    (a : Change P ((2-δ)*E) (1000*E) (1000*E) B (2^d) x y)
    (law : Laws P W) (h : W*d ≤ δ/2*E) : Saved P E B (δ/2) x y := by
  obtain ⟨C,G,L,e,u,c,g,l⟩ := a.split law
  refine ⟨C,G,L,e,law.mono u ?_,c,?_,l⟩
  · rw [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,Real.logb_self_eq_one
      (by norm_num : (1:ℝ) < 2)]
    linarith
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using g

end AtgCheck.StageDescent
