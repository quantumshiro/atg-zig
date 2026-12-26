import AtgCheck.S16PrimeCount

/-! Paying the logarithmic rounding loss at a fixed prime. Every
fixed polynomial power is allowed. -/
noncomputable section
namespace AtgCheck.Transfer.Growth
open Filter
open scoped Classical Topology

variable {J : Scale} {f g u v : ℕ → ℝ}

open OAI.NumberTheory.Transcendence Tensor Module NumberField

variable {I K : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {t d h : ℕ → ℕ} {p H Q M : ℕ → ℝ}

open Arith
variable {s : ∀ i, Finset (FinPlace (K i))} {r B : ℕ}

theorem faster (prec : Super J p) (height : ∀ᶠ i in atTop, p i ≤ H i)
    (over : Poly J (fun i => H i/p i)) (rate : Super J (fun i => Q i/p i)) :
    Super J (fun i => Q i/H i) := by
  have pos := (height.and (prec.dominates (Poly.const J 1))).mono fun i hi =>
    div_pos (zero_lt_one.trans_le (hi.2.trans hi.1)) (zero_lt_one.trans_le hi.2)
  apply (rate.div over pos).mono
  filter_upwards [prec.dominates (Poly.const J 1)] with i hi
  exact (div_div_div_cancel_right₀ (zero_lt_one.trans_le hi).ne' _ _).le

theorem high (prec : Super J p) (rate : Super J (fun i => Q i/p i)) : Super J Q := by
  apply prec.mono
  filter_upwards [prec.dominates (Poly.const J 1),rate.dominates (Poly.const J 1)] with i hi e
  exact (one_le_div (zero_lt_one.trans_le hi)).mp e

theorem pays (rate : Super J (fun i => Q i/H i)) (height : Super J H)
    (select : PositiveGap J f) (power : Poly J (fun i => (t i:ℝ))) :
    ∀ᶠ i in atTop, 42*t i*H i ≤ f i*Q i := by
  obtain ⟨d,hd⟩ := select
  have cost := ((Poly.const J 42).mul power).mul (Poly.power J d)
  filter_upwards [rate.dominates cost,hd,height.dominates (Poly.const J 1),J.large 0]
    with i hi he hh hj
  have hH := zero_lt_one.trans_le hh
  have a := (le_div_iff₀ hH).mp hi
  have p := pos_of_mul_pos_right (zero_lt_one.trans_le he) (by positivity)
  calc
    _ ≤ 42*t i*H i*(J.n i^d*f i) := le_mul_of_one_le_right (by positivity) he
    _ = f i * (42*t i*J.n i^d*H i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left a p.le

omit [∀ i, Fintype (I i)] in
theorem prime_budget (size : Poly J (fun i => bits (I i)))
    (disc : Poly J (fun i => threshold (K i))) (prec : Super J p)
    (height : ∀ᶠ i in atTop, p i ≤ H i) (rate : Super J (fun i => Q i/H i))
    (prime : r.Prime) (over : ∀ᶠ i in atTop, ∀ v ∈ s i, v.resPrime.val = r)
    (selected : PositiveGap J (fun i => Multiplier.gain (s i))) (B : ℕ) :
    ∀ᶠ i in atTop, Prime.Budget (I i) (s i) r (J i^B) (precision (p i)) (p i) (H i) (Q i) := by
  have big := prec.mono height
  have Qbig := high big rate
  have cost := (powers J B).add ((size.abs.add (Poly.const J 1)).mul (powers J B))
  filter_upwards [pays rate big selected (powers J B),plain_bits prec cost,over,height,
    J.large 1,prec.dominates (Poly.const J 1),big.dominates disc,
    big.dominates (size.add (Poly.const J 2)),Qbig.dominates (Poly.const J (6*Real.logb 2 r)),
    Qbig.dominates (Poly.const J 0),selected.positive]
    with i pay plain over hh hi hp hk hw base hQ hρ
  have ht : 1 ≤ J i^B := one_le_pow₀ (by unfold Scale.n at hi; exact_mod_cast hi)
  have hH : 0 ≤ H i := by linarith
  have low := plain.1.trans hh
  refine ⟨hH,hQ,by linarith,ht,low,hk,hw,plain.2,?_,?_⟩
  · have e := (pay.trans (mul_le_of_le_one_left hQ (Prime.mass_le_one prime over)))
    have hi : H i ≤ (J i^B:ℕ)*H i := le_mul_of_one_le_left hH (by exact_mod_cast ht)
    have le : ((J i^B-1:ℕ):ℝ) ≤ (J i^B:ℕ) := by exact_mod_cast Nat.sub_le _ _
    linarith only [e,hi,hH,low,mul_le_mul_of_nonneg_right le hH]
  linarith only [pay,mul_le_mul_of_nonneg_left base hρ.le]

end AtgCheck.Transfer.Growth
