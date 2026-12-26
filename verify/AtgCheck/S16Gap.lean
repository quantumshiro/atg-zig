import AtgCheck.S16Negligible

/-! Order of quantifiers in the final gap argument. The power exponent
is chosen before any polynomial bounds depending on the power. -/
noncomputable section
namespace AtgCheck.Transfer.Growth
open OAI.NumberTheory.Transcendence Tensor
open Filter
open scoped Classical Topology
variable {J : Scale} {m t d h N : ℕ → ℕ} {M P ε : ℕ → ℝ}

def PositiveGap (J : Scale) (g : ℕ → ℝ) :=
  ∃ d : ℕ, ∀ᶠ i in atTop, 1 ≤ J.n i ^ d * g i

variable {g A : ℕ → ℝ}

theorem wins (hg : PositiveGap J g) (ha : Poly J A) :
    ∃ B₀ : ℕ, 0 < B₀ ∧ ∀ B ≥ B₀, ∀ᶠ i in atTop, A i < J.n i ^ B * g i := by
  obtain ⟨d,h⟩ := hg
  obtain ⟨k,p⟩ := ha
  refine ⟨k+1+d,by omega,?_⟩
  intro B hB
  filter_upwards [p,h,J.large 2] with i hi hj hp
  have e : 0 < J.n i := by linarith
  have pos : 0 < g i := pos_of_mul_pos_right (zero_lt_one.trans_le hj) (by positivity)
  refine ((le_abs_self _).trans hi).trans_lt ?_
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by linarith : 1 ≤ J.n i) hB) pos.le)
  rw [pow_add,mul_assoc]
  apply lt_of_lt_of_le _ (le_mul_of_one_le_right (by positivity) hj)
  exact pow_lt_pow_right₀ (by linarith) (by omega)

theorem powers (J : Scale) (B : ℕ) :
    Poly J (fun i => ((J i^B:ℕ):ℝ)) := by simpa [Scale.n] using Poly.power J B

def width (J : Scale) (D : ℕ) (i : ℕ) := 3 + J.n i + J.n i^(D+1)

theorem width_poly (J : Scale) (D : ℕ) : Poly J (width J D) :=
  ((Poly.const J 3).add (Poly.scale J)).add (Poly.power J (D+1))

theorem width_bound (D : ℕ) (degree : Poly J (fun i => (d i:ℝ))) :
    ∀ᶠ i in atTop, Real.logb 2 (4*((d i * fine D (J i):ℕ):ℝ)+2) ≤ width J D i := by
  filter_upwards [(Super.exp J).dominates degree] with i hi
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),width,
    Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),Scale.n,←Nat.cast_pow,Real.rpow_natCast,
    Real.rpow_natCast,Nat.cast_mul,fine,Nat.cast_pow,Nat.cast_ofNat]
  have a : (1:ℝ) ≤ 2^(J i) := one_le_pow₀ (by norm_num)
  have b : (1:ℝ) ≤ 2^((J i)^(D+1)) := one_le_pow₀ (by norm_num)
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right hi (zero_le_one.trans b)]

theorem gap (hg : PositiveGap J g) (ha : Poly J A) (D : ℕ) :
    ∃ B₀ : ℕ, 0 < B₀ ∧ ∀ B ≥ B₀, ∀ d : ℕ → ℕ, Poly J (fun i => (d i:ℝ)) →
      ∀ᶠ i in atTop, 3*A i + 3*Real.logb 2
        (4*((Products.degree (J i ^ B) (d i)*fine D (J i):ℕ):ℝ)+2)+14 <
        47*((J i^B:ℕ):ℝ)*g i/100 := by
  obtain ⟨B₀,h₀,test⟩ := wins hg
    ((Poly.const J (100/47)).mul ((((Poly.const J 3).mul ha).add
      ((Poly.const J 3).mul (width_poly J D))).add (Poly.const J 14)))
  refine ⟨B₀,h₀,?_⟩
  intro B hB d hd
  have p : Poly J (fun i => (Products.degree (J i ^ B) (d i):ℝ)) := by
    simpa [Products.degree] using (Poly.const J 1).add ((powers J B).mul hd)
  filter_upwards [test B hB,width_bound D p] with i hi he
  rw [Nat.cast_pow]
  unfold Scale.n at hi
  linarith only [hi,he]

theorem count_bound (ht : Poly J (fun i => (t i:ℝ))) (hg : Poly J g) (ha : Poly J A)
    (count : ∀ᶠ i in atTop, Real.logb 2 (m i) ≤ t i*g i/100 + A i) :
    Envelope J none (fun i => (m i:ℝ)) := by
  apply Envelope.ordinary (((ht.mul hg).mul (Poly.const J (1/100))).add ha)
  filter_upwards [count] with i hi
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  rcases (Nat.cast_nonneg (α:=ℝ) (m i)).eq_or_lt with e|e
  · rw [←e]; positivity
  rw [← Real.logb_le_iff_le_rpow (by norm_num) e]
  linarith

end AtgCheck.Transfer.Growth
