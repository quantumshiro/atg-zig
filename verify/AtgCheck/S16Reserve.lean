import AtgCheck.S16Distinguished

/-! How the fourth power in the gain condition pays for the covering
threshold and for both non-special terms in the trace. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

open OAI.NumberTheory.Transcendence.TensorRate.Copy Multiplier
open NumberField.InfinitePlace
open Tensor Tensor.Robust


variable {P : Bound I} {d h q k t : ℕ} {M w g H A Q U δ e ε : ℝ}
variable {X Y : I → ℂ} {x y : I → K}

namespace Arch

def allowance (g : ℝ) (t : ℕ) (Q : ℝ) := g^2*t*Q/3

lemma mass_le_one (s : Finset (InfinitePlace K)) : Multiplier.mass s ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun w _ _ => (Place.weight_pos (Place.inf w)).le)).trans_eq (Place.sum_weight_inf K)

lemma reserve {ρ : ℝ} (hg : 0 < g) (hs : g ≤ 1/8) (hH : 0 ≤ H)
    (gain : H/g^4 ≤ ρ*Q) :
    16*t*H ≤ ρ*allowance g t Q := by
  have p : 16 ≤ 1/(3*g^2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc
    _ ≤ 1/(3*g^2)*t*H := by gcongr
    _ = g^2*t/3*(H/g^4) := by field_simp
    _ ≤ g^2*t/3*(ρ*Q) := mul_le_mul_of_nonneg_left gain (by positivity)
    _ = _ := by unfold allowance;ring

theorem pays (s : Finset (InfinitePlace K)) (hg : 0 < g) (hs : g ≤ 1/8)
    (ht : 1 ≤ t) (hH : 0 ≤ H) (hq : (q:ℝ) ≤ H) (hk : threshold K ≤ H)
    (debt : Height.debt x ≤ H) (gain : H/g^4 ≤ Multiplier.mass s*Q) :
    threshold K ≤ Multiplier.mass s * allowance g t Q - 4*t*H - q - t*Height.debt x := by
  have a := reserve (t:=t) hg hs hH gain
  have b : H ≤ t*H := le_mul_of_one_le_left hH (by exact_mod_cast ht)
  linarith only [a,b,mul_le_mul_of_nonneg_left debt (Nat.cast_nonneg (α:=ℝ) t),hk,hq]

def loss (K : Type) [Field K] [NumberField K] (q : ℕ) :=
  (finrank ℚ K:ℝ)*(3*(2:ℝ)^(-(q:ℝ)))

theorem negligible (s : Finset (InfinitePlace K)) (hg : 0 < g) (hs : g ≤ 1/8)
    (ht : 1 ≤ t) (hH : 0 ≤ H) (hq : (q:ℝ) ≤ H) (hb : 0 ≤ Q)
    (gain : H/g^4 ≤ Multiplier.mass s*Q) :
    (finrank ℚ K:ℝ)*((2:ℝ)^(-(q:ℝ)) + (2:ℝ)^(-(4*t*H))*2^(2*t*H) +
      2^allowance g t Q*2^(3*t*H-g^2*t*Q)) ≤ loss K q := by
  have a := (reserve (t:=t) hg hs hH gain).trans
    (mul_le_of_le_one_left (show 0 ≤ allowance g t Q by unfold allowance;positivity) (mass_le_one s))
  have b : H ≤ t*H := le_mul_of_one_le_left hH (by exact_mod_cast ht)
  have first : (2:ℝ)^(-(4*t*H))*2^(2*t*H) ≤ 2^(-(q:ℝ)) := by
    rw [←Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have second : (2:ℝ)^allowance g t Q*2^(3*t*H-g^2*t*Q) ≤ 2^(-(q:ℝ)) := by
    rw [←Real.rpow_add (by norm_num)]
    unfold allowance at a ⊢
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith only [first,second]) (Nat.cast_nonneg _)

end Arch
end AtgCheck.Transfer
