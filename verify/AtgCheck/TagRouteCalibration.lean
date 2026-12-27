import AtgCheck.TagRouteDeploy

/-! Uniform choices of mesh tolerances and a strictly positive rational dose. These selections depend on the structural data alone. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Calibration
variable {P : Params} {U : Rules} {H r h m : ℕ} {σ R : ℝ}

lemma tiny (B : ℝ) (p : 0 < a) :
    ∀ᶠ g : ℕ in atTop, B*(1/(g:ℝ)^2) ≤ a := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (B/a)),eventually_ge_atTop 1] with g e f
  have u : 1 ≤ (g:ℝ) := by exact_mod_cast f
  rw [mul_one_div,div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ p).mp (e.trans (by nlinarith))

lemma fine (R : ℝ) (p : 0 < η) :
    ∀ᶠ g : ℕ in atTop, R ≤ g*η/4 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*R/η))] with g e
  linarith only [(div_le_iff₀ p).mp e]

lemma small_factor (x y : ℝ) (a : 0 < b) (g : 0 < d) :
    ∃ t : ℚ, 0 < t ∧ x*t ≤ b ∧ y*t ≤ d := by
  have f : 0 < max 1 x := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have u : 0 < max 1 y := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨t,p,z⟩ := exists_rat_btwn (lt_min (div_pos a f) (div_pos g u))
  have e := lt_min_iff.mp z
  refine ⟨t,by exact_mod_cast p,?_,?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_right ..) p.le).trans
      (le_of_lt ((lt_div_iff₀ f).mp e.1))
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_right ..) p.le).trans
    (le_of_lt ((lt_div_iff₀ u).mp e.2))

lemma dose (H₀ : 0 < H) (s : ℕ) (hh : 0 < h) (hσ : 0 < σ) (p : 0 < ρ) :
    ∃ a : ℚ, 0 < a ∧ s*(a:ℝ) ≤ σ*(2*(1/(H:ℝ)))*(1/h) ∧
      Pile.curvature H σ s * a ≤ Pile.profit ρ h/2 :=
  small_factor _ _ (by positivity) (by unfold Pile.profit; positivity)

lemma large (x : ℝ) (p : 0 < a) :
    ∃ n : ℕ, 0 < n ∧ x/n ≤ a := by
  obtain ⟨n,h⟩ := exists_nat_gt (max 0 (x/a))
  obtain ⟨e,f⟩ := max_lt_iff.mp h
  exact ⟨n,by exact_mod_cast e,(div_le_iff₀ e).mpr
    ((div_lt_iff₀ p).mp f |>.le.trans_eq (mul_comm ..))⟩

end Calibration

end AtgCheck.TagRoute
