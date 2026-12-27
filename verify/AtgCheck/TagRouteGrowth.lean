import AtgCheck.TagRouteSortVolume
import AtgCheck.StageDescentHeights
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform comparisons of powers, polylogarithms and stretched exponentials used for arbitrary shorter heights. -/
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

lemma eventually (a : 0 < x) (A : ℝ) : ∀ᶠ g : ℕ in atTop, A ≤ (g:ℝ)^x :=
  ((tendsto_rpow_atTop a).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop A)

lemma separate (a : x < y) (A : ℝ) (b : 0 < B) :
    ∀ᶠ g : ℕ in atTop, A*(g:ℝ)^x ≤ B*(g:ℝ)^y := by
  filter_upwards [eventually (sub_pos.mpr a) (A/B),eventually_gt_atTop 0] with g e p
  have q := (div_le_iff₀ b).mp e
  have eq : (g:ℝ)^(y-x) * g^x = (g:ℝ)^y := by
    rw [← Real.rpow_add (by positivity),sub_add_cancel]
  calc
    _ ≤ ((g:ℝ)^(y-x)*B)*g^x := mul_le_mul_of_nonneg_right q (by positivity)
    _ = _ := by rw [mul_comm _ B,mul_assoc,eq]

lemma logPower (a : 0 < x) (d : ℕ) (A : ℝ) (b : 0 < B) :
    ∀ᶠ g : ℕ in atTop, A*(Real.log (g:ℝ))^d ≤ B*(g:ℝ)^x := by
  let e := x/(d+1)
  have p : 0 < e := by unfold e; positivity
  have l : e*d < x := by
    unfold e
    field_simp
    linarith
  have r := (isLittleO_log_rpow_atTop p).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [separate l |A| b,tendsto_natCast_atTop_atTop.eventually r,
    eventually_ge_atTop 1] with g u z h
  have h' : (1:ℝ) ≤ g := by exact_mod_cast h
  have t : 0 ≤ Real.log g := Real.log_nonneg h'
  change ‖Real.log (g:ℝ)‖ ≤ 1*‖(g:ℝ)^e‖ at z
  rw [one_mul,Real.norm_of_nonneg t,Real.norm_of_nonneg (by positivity)] at z
  rw [Real.rpow_mul_natCast (by positivity)] at u
  exact (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ t z d)
    (by positivity) (abs_nonneg _)).trans u

lemma exponential (a : 0 < x) (c : 0 < y) (A z : ℝ) :
    ∀ᶠ g : ℕ in atTop, A*(g:ℝ)^z ≤ (2:ℝ)^(y*(g:ℝ)^x) := by
  have h : (0:ℝ) < Real.log 2*y := mul_pos (Real.log_pos (by norm_num)) c
  filter_upwards [separate (show z < z+1 by linarith) A zero_lt_one,
    logPower a 1 (z+1) h,eventually_gt_atTop 0] with g l r u
  rw [one_mul] at l
  refine l.trans ?_
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<g),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.exp_le_exp]
  rw [pow_one] at r
  linarith only [r]

end Scale

end AtgCheck.TagRoute
