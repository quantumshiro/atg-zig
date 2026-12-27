import AtgCheck.TagRouteSummaryCost

/-! For at most 2^((log₂ h)^4) cells, the record length and any fixed polynomial work per record are V^o(1). -/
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

def top (h : ℕ) := (2:ℝ)^((Real.logb 2 h)^4)

lemma records (A : ℝ) (j : ℕ) (p : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ top h →
      r*(A*(h:ℝ)^j) ≤ (2:ℝ)^(ε*h) := by
  have t := half_pos p
  filter_upwards [logPower zero_lt_one 4 ((Real.log 2)⁻¹ ^ 4) t,
    exponential zero_lt_one t A j] with h a b r c
  rw [Real.rpow_one] at a
  rw [Real.rpow_natCast,Real.rpow_one] at b
  have u : (r:ℝ) ≤ (2:ℝ)^(ε/2*h) := by
    apply c.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Real.logb,div_eq_mul_inv,mul_pow,mul_comm]
    exact a
  refine (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg r)).trans ?_
  refine (mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ (2:ℝ)^(ε/2*h))).trans_eq ?_
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  ring

lemma counters (a n : ℕ) (p : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ top h →
      (r:ℝ)*(4*((a:ℝ)+1)*(n+2*(h:ℝ))) ≤ (2:ℝ)^(ε*h) := by
  filter_upwards [records (4*((a:ℝ)+1)*(n+2:ℝ)) 1 p,eventually_ge_atTop 1] with h y z r u
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)) (y r u)
  have x : (1:ℝ) ≤ h := by exact_mod_cast z
  rw [pow_one,mul_assoc _ ((n:ℝ)+2)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

end Scale

end AtgCheck.TagRoute
