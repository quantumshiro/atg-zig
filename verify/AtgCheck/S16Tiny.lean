import AtgCheck.S16Growth

/-! Closure of negligible errors under the operations used in transfer. -/
noncomputable section
namespace AtgCheck.Transfer.Growth
open Filter
open scoped Classical Topology

variable {J : Scale} {f g u v : ℕ → ℝ}

namespace Tiny

theorem small (h : Tiny J f) {a : ℝ} (ha : 0 < a) : ∀ᶠ i in atTop, |f i| ≤ a := by
  filter_upwards [h _ (Poly.const J a⁻¹)] with i hi
  rw [abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha,mul_one] at hi
  exact hi

theorem upper (h : Tiny J f) {a : ℝ} (ha : 0 < a) : ∀ᶠ i in atTop, f i ≤ a :=
  (h.small ha).mono fun _ hi => (le_abs_self _).trans hi

theorem mono (h : Tiny J f) (e : ∀ᶠ i in atTop, |g i| ≤ |f i|) : Tiny J g := by
  intro u p
  filter_upwards [h u p,e] with i hi hk
  exact (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans hi

theorem le (h : Tiny J f) (e : ∀ᶠ i in atTop, 0 ≤ g i ∧ g i ≤ f i) : Tiny J g := by
  apply h.mono
  filter_upwards [e] with i hi
  rw [abs_of_nonneg hi.1]
  exact hi.2.trans (le_abs_self _)

theorem poly (h : Tiny J f) : Poly J f :=
  (Poly.const J 1).mono (by simpa using h.small zero_lt_one)

theorem scaled (h : Tiny J f) (p : Poly J g) : Tiny J (fun i => g i * f i) := by
  intro u hu
  filter_upwards [h _ (hu.mul p)] with i hi
  rw [abs_mul,←mul_assoc,←abs_mul]
  exact hi

theorem mul (h : Tiny J f) (p : Poly J g) : Tiny J (fun i => f i * g i) :=
  by simpa only [mul_comm] using h.scaled p

theorem square (h : Tiny J f) : Tiny J (fun i => (f i)^2) :=
  by simpa only [pow_two] using h.mul h.poly

theorem sqrt (h : Tiny J f) : Tiny J (fun i => Real.sqrt (f i)) := by
  intro u p
  filter_upwards [h _ (p.pow 2)] with i hi
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,mul_pow]
  apply le_trans _ hi
  rw [abs_pow]
  gcongr
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (le_abs_self _)) 2).trans_eq
    (Real.sq_sqrt (abs_nonneg _))

theorem add (h : Tiny J f) (p : Tiny J g) : Tiny J (fun i => f i+g i) := by
  intro u v
  have b := ((Poly.const J 2).mul v)
  filter_upwards [h _ b,p _ b] with i hi hj
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hi hj
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (abs_nonneg _)).trans
  linarith

theorem ratio (h : Poly J f) (p : Super J g) : Tiny J (fun i => f i/g i) := by
  intro u v
  filter_upwards [p.dominates (v.abs.mul h.abs),p.atTop.eventually (eventually_gt_atTop 0)]
      with i hi hp
  rw [abs_div,abs_of_pos hp,←mul_div_assoc,div_le_one hp]
  exact hi

theorem exp (h : Super J f) : Tiny J (fun i => (2:ℝ)^(-f i)) := by
  have hi : Super J (fun i => (2:ℝ)^(f i)) := by
    apply (Super.exp J).mono
    filter_upwards [h.dominates (Poly.scale J)] with i e
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) e
  simpa [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] using ratio (Poly.const J 1) hi

theorem zero (J : Scale) : Tiny J (fun _ => 0) :=
  fun _ _ => by simp

end Tiny
end AtgCheck.Transfer.Growth
