import AtgCheck.S16ArchFinite

/-! Uniform bookkeeping in the tensor power exponent for Theorem
16.4. The scalar magnitudes use a single envelope chosen before B. -/
noncomputable section
namespace AtgCheck.Transfer.Growth
open Filter
open scoped Classical Topology

variable {J : Scale} {f g u v : ℕ → ℝ}

open OAI.NumberTheory.Transcendence Tensor Module NumberField

variable {I K : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {t d h : ℕ → ℕ} {p H Q M : ℕ → ℝ}


theorem PositiveGap.positive (lower : PositiveGap J g) :
    ∀ᶠ i in atTop, 0 < g i := by
  obtain ⟨d,h⟩ := lower
  filter_upwards [h] with i hi
  exact pos_of_mul_pos_right (zero_lt_one.trans_le hi) (by unfold Scale.n;positivity)

theorem small_poly (lower : PositiveGap J g) (small : Tendsto g atTop (𝓝 0)) : Poly J g := by
  apply (Poly.const J 1).le
  filter_upwards [lower.positive,small.eventually_le_const zero_lt_one] with i h p
  exact ⟨h.le,p⟩

theorem uniform (h : Envelope J none f) :
    ∃ D : ℕ, ∀ᶠ i in atTop, |f i| ≤ amplifier J (some D) i := by
  obtain ⟨u,⟨D,p⟩,q⟩ := h
  refine ⟨D,?_⟩
  filter_upwards [p,q] with i hi hj
  rw [amplifier,mul_one] at hj
  rw [amplifier,←Real.rpow_natCast,Nat.cast_pow]
  exact hj.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((le_abs_self _).trans hi))

theorem plain_bits (prec : Super J p) (cost : Poly J f) :
    ∀ᶠ i in atTop, (precision (p i):ℝ) ≤ p i ∧
      f i + precision (p i) ≤ p i ^ ((5:ℝ)⁻¹) := by
  have q := super_precision prec
  filter_upwards [q.dominates cost,q.dominates (Poly.const J 2),prec.dominates (Poly.const J 1)]
      with i hi hq hp
  have e := Nat.floor_le (show 0 ≤ p i ^ ((10:ℝ)⁻¹) from
    Real.rpow_nonneg (by linarith) _)
  change (precision (p i):ℝ) ≤ _ at e
  have a : (p i ^ ((10:ℝ)⁻¹))^2 = p i^((5:ℝ)⁻¹) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by linarith)]
    congr 1
    norm_num
  refine ⟨e.trans (Real.rpow_le_self_of_one_le hp (by norm_num)),?_⟩
  rw [←a]
  nlinarith

theorem loss (prec : Super J p) (rank : Poly J (fun i => Real.logb 2 (finrank ℚ (K i)))) :
    Tiny J (fun i => Arch.loss (K i) (precision (p i))) := by
  have env : Envelope J none (fun i => (finrank ℚ (K i):ℝ)) := by
    apply Envelope.ordinary rank
    filter_upwards with i
    have pos : 0 < (finrank ℚ (K i):ℝ) := by exact_mod_cast Module.finrank_pos
    rw [abs_of_pos pos,Real.rpow_logb (by norm_num) (by norm_num) pos]
  simpa only [Arch.loss,mul_assoc] using (env.mul (Envelope.const J none 3)).low
    (super_precision prec)

theorem scalar_bound (D : ℕ) (polynomial : Poly J g) (power : Poly J (fun i => (t i:ℝ)))
    (params : Envelope J (some D) M)
    (growth : ∀ᶠ i in atTop, |Q i| ≤ amplifier J (some D) i) :
    Envelope J (some D) (fun i => Arch.magnitude (M i) (g i) (t i) (Q i)) := by
  apply params.add
  refine ⟨_,(polynomial.pow 2).mul power,?_⟩
  filter_upwards [growth] with i hi
  rw [abs_of_pos (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold Arch.allowance
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (Q i),abs_nonneg (Q i)]) (by positivity)

theorem count_words {K : Type} [Field K] [NumberField K]
    (s : Finset (InfinitePlace K)) (t : ℕ) {g : ℝ}
    (hg : 0 < g) (hs : g ≤ 1) (small : Power.penalty g ≤ 1/100) :
    Real.logb 2 (Arch.count s g t) ≤ t*g/100 + Real.logb 2 (finrank ℚ K) := by
  have pos : 0 < finrank ℚ K := Module.finrank_pos
  rw [Arch.count,Fintype.card_prod,Nat.cast_mul]
  rcases (Nat.zero_le (Fintype.card (Trace.Chosen s))).eq_or_lt with e|e
  · rw [←e,Nat.cast_zero,zero_mul,Real.logb_zero]
    exact add_nonneg (by positivity)
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast pos))
  rw [Real.logb_mul (by positivity) (by positivity),add_comm]
  exact add_le_add ((Power.words t hg hs).trans (by
      rw [div_eq_mul_one_div (t*g:ℝ)]
      exact mul_le_mul_of_nonneg_left small (by positivity)))
    (Real.logb_le_logb_of_le (by norm_num) (by positivity) (Nat.cast_le.mpr (Trace.count s)))

end AtgCheck.Transfer.Growth
