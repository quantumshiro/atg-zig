import AtgCheck.TagRouteBins

/-! Exact volume inequalities for all physical or enabled batches. Choosing b₀ with r+1 ≤ 2^b₀ pays for one incomplete child per group. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Packing
variable {w h b m u v : ℕ}

lemma ceiling (w h actual : ℕ) :
    slots actual h * (2*h*w) ≤ 2*(actual*w) + 2*h*w := by
  linarith only [Nat.mul_le_mul_right (2*w) (surplus actual h)]

variable [Fintype I]

lemma batches (a : I → ℕ) (w h : ℕ) :
    (∑ i, slots (a i) h) * (2*h*w) ≤
      2*((∑ i, a i)*w) + Fintype.card I * (2*h*w) := by
  have q := sum_le_sum (s:=univ) fun i _ => ceiling w h (a i)
  rwa [← sum_mul,sum_add_distrib,← mul_sum,← sum_mul,sum_const,card_univ,nsmul_eq_mul] at q

lemma padding (walk : I → ℕ) (p : (w:ℝ) ≤ t) :
    (((∑ i, slots (walk i) w)*w:ℕ):ℝ) ≤ ∑ i, ((walk i:ℝ)+t) := by
  rw [sum_mul,Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  exact (show ((slots (walk i) w*w:ℕ):ℝ) ≤ walk i + (w:ℝ) by
    exact_mod_cast surplus (walk i) w).trans (add_le_add le_rfl p)

lemma remainder {s r a b : ℕ} (small : s ≤ n) (groups : a*s ≤ r*n+s)
    (height : (r+1)*(2*h) ≤ s) (width : w ≤ b) :
    a*(2*h*w) ≤ n*b := by
  have z := (Nat.mul_le_mul_left a height).trans groups
  have y : (a*(2*h))*(r+1) ≤ n*(r+1) := by linarith only [z,small]
  have e := Nat.le_of_mul_le_mul_right y (Nat.succ_pos _)
  rw [← mul_assoc]
  exact Nat.mul_le_mul e width

lemma shift {s r a b e : ℕ} (small : 2^(a+b) ≤ n) (groups : s*2^(a+b) ≤ r*n+2^(a+b))
    (allowance : r+1 ≤ 2^b) (width : w ≤ e) :
    s*(2^a*w) ≤ n*e := by
  have z : (r+1)*2^a ≤ 2^(a+b) := by
    rw [pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ allowance
  have q := (Nat.mul_le_mul_left s z).trans groups
  have y : (s*2^a)*(r+1) ≤ n*(r+1) := by linarith only [q,small]
  rw [← mul_assoc]
  exact Nat.mul_le_mul (Nat.le_of_mul_le_mul_right y (Nat.succ_pos _)) width

end Packing

end AtgCheck.TagRoute
