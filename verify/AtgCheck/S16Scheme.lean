import AtgCheck.S16Sheets

/-! Explicit row costs on all sheets of a measurable subset of
relative mass at least one half. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

open Tensor TensorRate.Copy MeasureTheory
variable {C : Rules K₀ n m b h W} {τ : K₀ →+* K} {σ : K →+* ℂ}
  {s : Sheets C (σ.comp τ)} {R : ℝ}


def sampleBits (D : ℕ) (R : ℝ) := R*((D:ℝ)+1)*Real.logb 2 (2*((D:ℝ)+2))
def rowBits (l W : ℕ) (R : ℝ) := sampleBits (l*W) R + R + R*l

lemma half (u : Polydisc n) (E : Set (Domain n)) (hm : MeasurableSet E)
    (inside : ∀ x ∈ E, u.contains x) (mass : 1/2 ≤ u.measure.real E) (D : ℕ)
    (control : u.loss ≤ R) :
    ∃ g : Scheme n D, (∀ i, g.point i ∈ E) ∧
      ∀ j i, ‖g.multiplier j i‖ ≤ (2:ℝ)^sampleBits D R := by
  obtain ⟨g,h,e⟩ := separated u.axis u.coefficient_pos u.control E hm u.radius_pos
    (fun x hx => u.bound x (inside x hx)) (by norm_num : (0:ℝ) < 1/2) mass D
  refine ⟨g,h,fun j i => ?_⟩
  have bound := log_cost (n:=n) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    u.factor_ge_one (e j i)
  apply le_trans (le_max_right (1:ℝ) _)
  rw [←Real.logb_le_iff_le_rpow (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left ..))]
  apply bound.trans
  rw [show ((D:ℝ)+2)/(1/2) = 2*((D:ℝ)+2) by ring,sampleBits]
  have le : 0 ≤ Real.logb 2 (2*((D:ℝ)+2)) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) D])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right control (by positivity)) le

def sampled (s : Sheets C (σ.comp τ)) (g : Scheme n D) (ok : ∀ i, s.disc.contains (g.point i))
    (i : Columns n b D) := s.point (g.point i.1) (ok i.1) i.2

def multiplier (s : Sheets C (σ.comp τ)) (g : Scheme n D)
    (ok : ∀ i, s.disc.contains (g.point i)) (l : ℕ) (j i : Columns n b D) :=
  inverse g (fun k => roots s (g.point k) (ok k)) j i * (sampled s g ok i).den^l

theorem row_bound (control : Control s R) (g : Scheme n (l*W))
    (ok : ∀ i, s.disc.contains (g.point i))
    (e : ∀ j i, ‖g.multiplier j i‖ ≤ (2:ℝ)^sampleBits (l*W) R)
    (j i : Columns n b (l*W)) :
    ‖multiplier s g ok l j i‖ ≤ (2:ℝ)^rowBits l W R := by
  simp only [multiplier,inverse,norm_mul,norm_pow,rowBits,
    Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul (mul_le_mul (e _ _) (control.inverse _ _ _ _) (norm_nonneg _) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) (control.den _ _ _) _) (by positivity) (by positivity)

end AtgCheck.Transfer.Chart
