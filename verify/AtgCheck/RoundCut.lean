import AtgCheck.RoundHigh

/-! The padded cut width across all N rounds, equation (10.8).
The structural coefficient C may include the initial bundling
constant as well as the incident degree and exception factors. -/
namespace AtgCheck.Halving.Scale
open Filter Finset
open scoped Topology
variable {h j b n m u v l k a x y z c r S N C K L : ℕ}

theorem allowance (b : N≤rounds h L) : N≤power (unit h) := by
  have q := round_limit b
  exact le_trans (by omega : N≤unit h) Nat.lt_two_pow_self.le

lemma absorb (cost : x*power a ≤ S*power b) (budget : b+c≤a) :
    x*power c ≤ S := by
  apply Nat.le_of_mul_le_mul_right _ (positive b)
  rw [mul_assoc,product,add_comm c]
  exact (Nat.mul_le_mul_left _ (mono budget)).trans cost

lemma cut_allowance (sz : 64≤unit h) (hs : C≤power (unit h)) (b : N≤rounds h L) :
    N*C*upper h 252*upper h 30 ≤ lower h 49*bundle h := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (approximations h).1)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (allowance b) hs)))
  simp only [lower,upper,product]
  apply mono
  linarith only [sz]

theorem cut_width (sz : 64≤unit h) (hs : C≤power (unit h)) (b : N≤rounds h L)
    (W H B : ℕ → ℕ)
    (high : ∀ i<N, lower h 49 ≤ H i)
    (pad : ∀ i<N, B i ≤ upper h 252)
    (one : ∀ i<N, W i*H i*bundle h ≤ C*S*B i) :
    (∑ i ∈ range N, W i)*upper h 30 ≤ S := by
  have each (i) (hi : i<N) :
      W i*(lower h 49*bundle h) ≤ S*(C*upper h 252) := by
    calc
      _ ≤ W i*(H i*bundle h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (high i hi))
      _ ≤ C*S*B i := by rw [← mul_assoc]; exact one i hi
      _ ≤ C*S*upper h 252 := Nat.mul_le_mul_left _ (pad i hi)
      _ = _ := by ring
  have sum := sum_le_sum (s:=range N) (fun i hi => each i (mem_range.mp hi))
  rw [← sum_mul,sum_const,card_range,smul_eq_mul] at sum
  have a := cut_allowance sz hs b
  apply Nat.le_of_mul_le_mul_right _ (show 0<lower h 49*bundle h from
    Nat.mul_pos (positive _) (positive _))
  calc
    _ = (∑ i ∈ range N, W i)*(lower h 49*bundle h)*upper h 30 := by ring
    _ ≤ N*(S*(C*upper h 252))*upper h 30 := Nat.mul_le_mul_right _ sum
    _ = S*(N*C*upper h 252*upper h 30) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ a

theorem cut_asymptotic (C L : ℕ) :
    ∀ᶠ h in atTop, ∀ N S : ℕ, N≤rounds h L → ∀ W H B : ℕ → ℕ,
    (∀ i<N, lower h 49 ≤ H i) →
    (∀ i<N, B i ≤ upper h 252) →
    (∀ i<N, W i*H i*bundle h ≤ C*S*B i) →
    ((∑ i ∈ range N, W i):ℝ) ≤ (S:ℝ)*(h:ℝ)^(-0.03:ℝ) := by
  filter_upwards [eventual C,eventually_gt_atTop 0] with h t hp
  intro N S b W H B high pad one
  have e := bound hp.ne' (cut_width t.1 t.2 b W H B high pad one)
  rw [show (-0.03:ℝ) = -((30:ℕ):ℝ)/1000 by norm_num,neg_div]
  simpa only [Nat.cast_sum] using e

end AtgCheck.Halving.Scale
