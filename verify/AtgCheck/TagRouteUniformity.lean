import AtgCheck.TagRouteNegligible

/-! The lower endpoint (log₂ h)² makes all local bounds uniform over g. A complete h-bit summary fits within the child slot count at every admissible height. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Scale
open StageDescent.Series
variable {κ d t v A B : ℝ} {g w r j b m h G : ℕ}

def allowed (h g : ℕ) := (Real.logb 2 h)^2 ≤ g ∧ g ≤ h

theorem uniform {P : ℕ → Prop} (a : ∀ᶠ g in atTop, P g) :
    ∀ᶠ h : ℕ in atTop, ∀ g, allowed h g → P g := by
  obtain ⟨n,e⟩ := eventually_atTop.mp a
  filter_upwards [eventually_ge_atTop (2^n),eventually_ge_atTop 2] with h l u g z
  have b : (0:ℝ) < h := by exact_mod_cast (show 0<h by omega)
  have c : (1:ℝ) ≤ Real.logb 2 h := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) b,Real.rpow_one]
    exact_mod_cast u
  have y : (n:ℝ) ≤ Real.logb 2 h := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) b,Real.rpow_natCast]
    exact_mod_cast l
  exact e g (by exact_mod_cast (show (n:ℝ) ≤ g by nlinarith only [c,y,z.1]))

lemma fitsSummary (u : 0 < t) (a : t < 1) (b : ℕ) :
    ∀ᶠ g : ℕ in atTop, ∀ h, allowed h g → h ≤ 2^(first t b g) := by
  have ub := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (1/(7/8*t)^2))
  filter_upwards [ub,height b u a,eventually_gt_atTop 0] with g y x g₀ h z
  have hp : 0 < h := g₀.trans_le z.2
  have e := (div_le_iff₀ (by positivity : 0 < (7/8*t)^2)).mp y
  have lower : Real.logb 2 h ≤ (first t b g:ℝ) := by
    refine le_trans ?_ x.2.1
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    have step := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) g)
    exact z.1.trans (by linarith only [step])
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hp),Real.rpow_natCast] at lower
  exact_mod_cast lower

lemma largeWord (u : 0 < t) (a : t < 1) (b : ℕ) (k : 0 < κ) (x : ℝ) :
    ∀ᶠ g : ℕ in atTop, x ≤ (width κ (first t b g):ℝ) := by
  have z := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (max 1 x/(7/8*t)))
  filter_upwards [z,height b u a] with g p h
  have l : max 1 x ≤ (first t b g:ℝ) :=
    ((div_le_iff₀ (by positivity : 0 < 7/8*t)).mp p).trans (by rw [mul_comm]; exact h.2.1)
  have s := Real.rpow_le_rpow_of_exponent_le ((le_max_left ..).trans l)
    (show 1 ≤ 1+κ by linarith)
  rw [Real.rpow_one] at s
  exact ((le_max_right ..).trans l).trans (s.trans (Nat.le_ceil _))

end Scale

end AtgCheck.TagRoute
