import AtgCheck.TagRouteSafe
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact integral of j, including the flat part below T⁴. Monotonicity gives the bound for each interval of the descending mesh. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Penalty
open intervalIntegral
open MeasureTheory (volume ae_restrict_mem)
variable {P : Params} {W : ℕ}

def earned (P : Params) (u : ℝ) := ∫ x in 0..u, P.j x

lemma cutoff (P : Params) : 0 < P.T^4 := pow_pos P.T_pos _

lemma pos (P : Params) (s : ℝ) (hs : 0 < s) : 0 < P.j s :=
  mul_pos P.β_pos (lt_min (one_div_pos.mpr hs) (one_div_pos.mpr (cutoff P)))

lemma j_low (hs : 0 < s) (h : s ≤ P.T^4) : P.j s = P.β*(1/P.T^4) := by
  rw [Params.j,min_eq_right (one_div_le_one_div_of_le hs h)]

lemma j_high (h : P.T^4 ≤ s) : P.j s = P.β*(1/s) := by
  rw [Params.j,min_eq_left (one_div_le_one_div_of_le (cutoff P) h)]

lemma decreasing (P : Params) (hs : 0 < s) (e : s ≤ t) : P.j t ≤ P.j s :=
  mul_le_mul_of_nonneg_left (min_le_min_right _ (one_div_le_one_div_of_le hs e)) P.β_pos.le

lemma integrable (P : Params) (hu : 0 ≤ u) : IntervalIntegrable P.j volume 0 u := by
  let g : ℝ → ℝ := fun x => P.β * (1/(max x (P.T^4)))
  have c : Continuous g := continuous_const.mul
    (continuous_const.div (continuous_id.max continuous_const)
      (fun _ => (lt_of_lt_of_le (cutoff P) (le_max_right ..)).ne'))
  refine IntervalIntegrable.congr (g:=P.j) ?_ (c.intervalIntegrable 0 u)
  rw [Set.uIoc_of_le hu]
  intro x hx
  rcases le_total x (P.T^4) with a|a
  · simp only [g,max_eq_right a,j_low hx.1 a]
  simp only [g,max_eq_left a,j_high a]

lemma nn (P : Params) (hu : 0 ≤ u) : 0 ≤ earned P u :=
  integral_nonneg_of_ae_restrict hu
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs => mul_nonneg P.β_pos.le
      (le_min (one_div_nonneg.mpr hs.1) (one_div_pos.mpr (cutoff P)).le))

lemma pays (P : Params) (ht : 0 ≤ t) (h : t ≤ s) :
    earned P t + (s-t)*P.j s ≤ earned P s := by
  have i := (integrable P ht).symm.trans (integrable P (ht.trans h))
  have e := integral_mono_on_of_le_Ioo (μ:=volume) h
    (intervalIntegrable_const (c:=P.j s)) i (fun x hx =>
      decreasing P (lt_of_le_of_lt ht hx.1) hx.2.le)
  rw [integral_const,smul_eq_mul] at e
  exact (add_le_add le_rfl e).trans_eq (integral_add_adjacent_intervals (integrable P ht) i)

lemma integral (P : Params) (h : P.T^4 ≤ 1) :
    earned P 1 = P.β * (1+Real.log (1/P.T^4)) := by
  have a : 0 < P.T^4 := cutoff _
  have b := integrable P a.le
  have c := b.symm.trans (integrable P zero_le_one)
  have d : (0:ℝ) ∉ Set.uIcc (P.T^4) 1 := by
    rw [Set.uIcc_of_le h]
    exact fun e => (not_le.mpr a) e.1
  have e : ∫ x in (0:ℝ)..P.T^4, P.j x =
      ∫ _ in (0:ℝ)..P.T^4, P.β*(1/P.T^4) := by
    apply integral_congr_ae
    rw [Set.uIoc_of_le a.le]
    exact Eventually.of_forall fun _ g => j_low g.1 g.2
  have f : ∫ x in P.T^4..(1:ℝ), P.j x =
      ∫ x in P.T^4..(1:ℝ), P.β*(1/x) := by
    apply integral_congr
    rw [Set.uIcc_of_le h]
    exact fun _ g => j_high g.1
  rw [earned,← integral_add_adjacent_intervals b c,e,f,integral_const,
    smul_eq_mul,integral_const_mul,integral_one_div d]
  have p := P.T_pos
  field_simp
  ring

lemma dyadic (w : P.W = W) (t : P.t = 1/(2:ℝ)^W) :
    earned P 1 = 1/(W:ℝ)^2 * (1+8*W*Real.log 2) := by
  have h : P.T^4 ≤ 1 := by
    rw [Params.T,t]
    exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (by positivity)
      (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans
        (by norm_num)))
  rw [integral _ h,Params.β,w,Params.T,t,Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_pow,
    Real.log_pow,one_div ((2:ℝ)^W),Real.log_inv,Real.log_pow]
  push_cast
  ring

lemma bound (g : 10 ≤ W) (w : P.W = W) (t : P.t = 1/(2:ℝ)^W) :
    earned P 1 ≤ 1 := by
  have a : (10:ℝ) ≤ W := by exact_mod_cast g
  rw [dyadic w t,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  have b := Real.log_le_sub_one_of_pos (x:=2) (by norm_num)
  nlinarith

end Penalty

end AtgCheck.TagRoute
