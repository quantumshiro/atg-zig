import AtgCheck.S16Select
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The number of signed products is small uniformly in the power.
The weighted binomial sum works even when the cutoff is zero. -/
noncomputable section
namespace AtgCheck.Transfer.Power
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open scoped Classical
open Finset
variable {I K : Type} {t k : ℕ} {A e : ℝ}

open Filter
open scoped Topology

variable {g : ℝ}

def limit (g : ℝ) (t : ℕ) := ⌊g^2*t⌋₊

theorem below (g : ℝ) (t : ℕ) : (limit g t:ℝ) ≤ g^2*t := Nat.floor_le (by positivity)

theorem above (g : ℝ) (t : ℕ) : g^2*t < (limit g t:ℝ)+1 := Nat.lt_floor_add_one _

theorem slack (t : ℕ) (hg : 0 ≤ g) (hs : g ≤ 1/8) :
    2*limit g t*(1+g) ≤ t*g/2 := by
  have h : 2*g*(1+g) ≤ 1/2 := by nlinarith
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (below g t) (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ t*g by positivity)]

theorem weighted (t k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1) :
    ((small t k).card:ℝ)*x^k ≤ (1+x)^t := by
  have eq : ∑ s ∈ (univ : Finset (Fin t)).powerset, x^s.card = (1+x)^t := by
    simpa [add_comm] using (prod_add (fun _ => x) (fun _ => (1:ℝ)) (univ : Finset (Fin t))).symm
  rw [←eq,←nsmul_eq_mul,←sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show small t k ⊆ _ from filter_subset _ _) (fun _ _ _ => by positivity))
  exact sum_le_sum fun s h => pow_le_pow_of_le_one hx hs ((member _).mp h)

def penalty (g : ℝ) := 2*(g + g/Real.log 2 - 2*(g*Real.log g)/Real.log 2)

theorem penalty_small {g : ℕ → ℝ} (h : Tendsto g atTop (𝓝 0)) :
    ∀ᶠ i in atTop, penalty (g i) ≤ 1/100 := by
  have c : Continuous penalty := by
    unfold penalty
    exact continuous_const.mul ((continuous_id.add
      (continuous_id.div_const _)).sub ((continuous_const.mul Real.continuous_mul_log).div_const _))
  exact (c.continuousAt.tendsto.comp h).eventually_le_const (by norm_num [penalty])

lemma first (t k : ℕ) (hg : 0 < g) (hs : g ≤ 1) (hk : (k:ℝ) ≤ g^2*t) :
    Real.logb 2 (small t k).card ≤ t * (g^2 / Real.log 2 - g^2 * (2*Real.logb 2 g)) := by
  have pos : 0 < ((small t k).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (small t k).Nonempty from ⟨∅,by simp⟩)
  have l := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (weighted t k (by positivity : 0 ≤ g^2) (by nlinarith))
  rw [Real.logb_mul pos.ne' (by positivity),Real.logb_pow,Real.logb_pow,Real.logb_pow] at l
  have hlog : Real.logb 2 (1+g^2) ≤ g^2/Real.log 2 := by
    unfold Real.logb
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  have neg : Real.logb 2 g ≤ 0 := by
    simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hg hs
  push_cast at l
  linarith only [l,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonpos_right hk neg]

theorem words (t : ℕ) (hg : 0 < g) (hs : g ≤ 1) :
    Real.logb 2 (Fintype.card (Word t (limit g t))) ≤ t*g*penalty g := by
  let k := limit g t
  have pos : 0 < ((small t k).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (small t k).Nonempty from ⟨∅,by simp⟩)
  have c := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < (Fintype.card (Word t k):ℝ)) (Nat.cast_le.mpr (count_words t k))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at c
  push_cast at c
  have a := first t k hg hs (below g t)
  have b : (k:ℝ) ≤ g^2*t := below g t
  apply c.trans
  unfold penalty
  simp only [Real.logb,div_eq_mul_inv] at a ⊢
  linarith only [a,b]

end AtgCheck.Transfer.Power
