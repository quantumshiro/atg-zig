import AtgCheck.CircuitImage

/-! The coefficient-height bound in the last paragraph of §17.
The explicit constant applies to all dimensions, including size one. -/
noncomputable section
namespace AtgCheck.Circuit
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Finset
open scoped Classical Matrix
variable {I O M V A J X R : Type}
open scoped Real
variable {H : ℝ} {N : Type}

def mass (d r : ℕ) := d * (d*(1+d))^r

lemma log_one {d : ℝ} (h : 1 ≤ d) : Real.logb 2 (1+d) ≤ 1 + Real.logb 2 d := by
  have p : 0 < d := by linarith
  have bound := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < 1+d) (show 1+d ≤ 2*d by linarith)
  rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_self_eq_one (by norm_num)] at bound
  exact bound

theorem mass_bound {d : ℕ} (hd : 0 < d) (r : ℕ) :
    Real.logb 2 (1+mass d r) ≤ 2 * ((r:ℝ)+1) * (Real.logb 2 d+1) := by
  have l : (1:ℝ) ≤ d := by exact_mod_cast hd
  have p : 0 < mass d r := by unfold mass;positivity
  have lo : 0 ≤ Real.logb 2 d := Real.logb_nonneg (by norm_num) l
  have hi : (1:ℝ) ≤ mass d r := by exact_mod_cast p
  apply (log_one hi).trans
  simp only [mass,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have dp : (0:ℝ) < d := by linarith
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,
    Real.logb_mul (by positivity) (by positivity)]
  linarith only [lo,Nat.cast_nonneg (α:=ℝ) r,
    mul_le_mul_of_nonneg_left (log_one l) (Nat.cast_nonneg (α:=ℝ) r)]

theorem mass_bits (M : Type) [Fintype M] [Nonempty M] (r : ℕ) :
    Real.logb 2 (1+mass (Fintype.card M) r) ≤ 2 * ((r:ℝ)+1) * (bits M+1) := by
  rw [bits_eq]
  exact mass_bound Fintype.card_pos r

end AtgCheck.Circuit
