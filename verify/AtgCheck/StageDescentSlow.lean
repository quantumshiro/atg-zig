import AtgCheck.S16Growth
import AtgCheck.StageDescentExact

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

open AtgCheck.Transfer.Growth

/-! Quantifiers for polylogarithmic and subpolynomial overhead.
The same estimates apply at both scales n=log₂ h and h=log₂ V. -/

def power (J : Scale) (a : ℝ) (i : ℕ) := (2:ℝ)^(a*J.n i)

namespace power
variable {J : Scale} {a b : ℝ} {i : ℕ}

lemma pos : 0 < power J a i := by unfold power; positivity

lemma mono (h : a ≤ b) : power J a i ≤ power J b i :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg (J i)))

lemma add : power J (a+b) i = power J a i * power J b i := by
  rw [power,add_mul, Real.rpow_add (by norm_num)]
  rfl

lemma neg : power J (-a) i = (power J a i)⁻¹ := by
  rw [power,neg_mul,Real.rpow_neg (by norm_num)]
  rfl

lemma zero : power J 0 i = 1 := by simp [power]

lemma unit (h : 0 ≤ a) : 1 ≤ power J a i :=
  zero (J:=J) (i:=i) ▸ mono h

lemma atTop (J : Scale) (h : 0 < a) : Tendsto (power J a) Filter.atTop Filter.atTop := by
  have t := (tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow
    (by norm_num : (1:ℝ) < 2) h)).comp J.tends
  change Tendsto (fun i => power J a i) Filter.atTop Filter.atTop
  simpa only [power, Scale.n, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    Function.comp_def] using t

lemma super (J : Scale) (h : 0 < a) : Super J (power J a) := by
  intro d
  have t := (tendsto_pow_const_div_const_pow_of_one_lt d (Real.one_lt_rpow
    (by norm_num : (1:ℝ) < 2) h)).comp J.tends
  filter_upwards [t.eventually_le_const zero_lt_one] with i hi
  rw [power, Scale.n, Real.rpow_mul_natCast (by norm_num)]
  exact (div_le_one (by positivity : 0 < ((2:ℝ)^a)^(J i))).mp hi

end power

/-- f = 2^{o(J)}, as an eventual upper bound. -/
def Slow (J : Scale) (f : ℕ → ℝ) :=
  ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop, |f i| ≤ power J a i

namespace Slow
variable {J : Scale} {f g : ℕ → ℝ}

theorem poly (p : Poly J f) : Slow J f :=
  fun _ h => (power.super J h).dominates p.abs

theorem const (J : Scale) (c : ℝ) : Slow J (fun _ => c) := poly (Poly.const ..)

theorem le (h : Slow J f) (e : ∀ᶠ i in atTop, 0 ≤ g i ∧ g i ≤ f i) :
    Slow J g := by
  intro a ha
  filter_upwards [h a ha,e] with i hi he
  rw [abs_of_nonneg he.1]
  exact he.2.trans ((le_abs_self (f i)).trans hi)

theorem mul (h : Slow J f) (k : Slow J g) : Slow J (fun i => f i*g i) := by
  intro a ha
  filter_upwards [h _ (half_pos ha), k _ (half_pos ha)] with i hi hk
  rw [abs_mul, ← add_halves a,power.add]
  exact mul_le_mul hi hk (abs_nonneg _) power.pos.le

theorem add (h : Slow J f) (k : Slow J g) : Slow J (fun i => f i+g i) := by
  intro a ha
  filter_upwards [h _ (half_pos ha), k _ (half_pos ha),
    (power.atTop J (half_pos ha)).eventually (eventually_ge_atTop 2)] with i hi hk hu
  apply (abs_add_le ..).trans ((add_le_add hi hk).trans ?_)
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right hu power.pos.le).trans
  rw [← power.add,add_halves]

theorem pow (h : Slow J f) (d : ℕ) : Slow J (fun i => f i ^ d) := by
  induction d with
  | zero => simpa using const J 1
  | succ d ih => simpa only [pow_succ] using ih.mul h

theorem bound (h : Slow J f) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, f i ≤ power J a i :=
  (h _ ha).mono fun _ hi => (le_abs_self _).trans hi

theorem ratio (h : Slow J f) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => f i / power J a i) atTop (𝓝 0) := by
  have k := tendsto_inv_atTop_zero.comp (power.atTop J (half_pos ha))
  apply squeeze_zero_norm' _ k
  filter_upwards [h _ (half_pos ha)] with i hi
  rw [Real.norm_eq_abs, abs_div,abs_of_pos power.pos]
  change _ ≤ (power J (a/2) i)⁻¹
  calc
    _ ≤ power J (a/2) i / power J a i := div_le_div_of_nonneg_right hi power.pos.le
    _ = _ := by
      rw [show power J a i = power J (a/2) i * power J (a/2) i by
        rw [←power.add,add_halves]]
      have : 0 < power J (a/2) i := power.pos
      field_simp

end Slow
end AtgCheck.StageDescent
